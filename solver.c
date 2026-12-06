// Rubik's cube IDA* solver core (C -> WASM). Deterministic: node budgets only.
// Coordinates: corner perm (40320), twist (2187), flip (2048), slice (495),
// two 6-edge pattern databases (perm+orientation, 665280*64 states each),
// corner PDB (cp,tw) joint (40320*2187), plus TS/FS/TF pair tables.
// Heuristic = max of all PDBs (all admissible). Search: branch-and-bound
// DFS for any solution of length <= L, children ordered by heuristic.
typedef unsigned char uint8_t; typedef signed char int8_t;
typedef unsigned short uint16_t; typedef short int16_t;
typedef unsigned int uint32_t; typedef int int32_t;
typedef unsigned long long uint64_t; typedef long long int64_t;
typedef unsigned long size_t;
#define UINT64_MAX 18446744073709551615ULL
#define NULL ((void*)0)
void* malloc(size_t); void free(void*); void* calloc(size_t,size_t);
void* memset(void*,int,size_t); void* memcpy(void*,const void*,size_t);
void qsort(void*,size_t,size_t,int(*)(const void*,const void*));

// ---- Cubie model (same conventions as the JS entry) ----
static const int8_t BASIC_CP[6][8] = {
  {3,0,1,2,4,5,6,7},{4,1,2,0,7,5,6,3},{1,5,2,3,0,4,6,7},
  {0,1,2,3,5,6,7,4},{0,2,6,3,4,1,5,7},{0,1,3,7,4,5,2,6}};
static const int8_t BASIC_CO[6][8] = {
  {0,0,0,0,0,0,0,0},{2,0,0,1,1,0,0,2},{1,2,0,0,2,1,0,0},
  {0,0,0,0,0,0,0,0},{0,1,2,0,0,2,1,0},{0,0,1,2,0,0,2,1}};
static const int8_t BASIC_EP[6][12] = {
  {3,0,1,2,4,5,6,7,8,9,10,11},{8,1,2,3,11,5,6,7,4,9,10,0},
  {0,9,2,3,4,8,6,7,1,5,10,11},{0,1,2,3,5,6,7,4,8,9,10,11},
  {0,1,10,3,4,5,9,7,8,2,6,11},{0,1,2,11,4,5,6,10,8,9,3,7}};
static const int8_t BASIC_EO[6][12] = {
  {0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,0,0,0,0,0,0,0,0,0},
  {0,1,0,0,0,1,0,0,1,1,0,0},{0,0,0,0,0,0,0,0,0,0,0,0},
  {0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,1,0,0,0,1,0,0,1,1}};

typedef struct { int8_t cp[8], co[8], ep[12], eo[12]; } Cube;
static Cube MOVES_T[18];
static void composeT(const Cube*a,const Cube*b,Cube*o){
  for(int i=0;i<8;i++){ o->cp[i]=a->cp[b->cp[i]]; o->co[i]=(a->co[b->cp[i]]+b->co[i])%3; }
  for(int i=0;i<12;i++){ o->ep[i]=a->ep[b->ep[i]]; o->eo[i]=(a->eo[b->ep[i]]+b->eo[i])%2; }
}
static void applyT(const Cube*c,const Cube*t,Cube*o){
  for(int i=0;i<8;i++){ o->cp[i]=c->cp[t->cp[i]]; o->co[i]=(c->co[t->cp[i]]+t->co[i])%3; }
  for(int i=0;i<12;i++){ o->ep[i]=c->ep[t->ep[i]]; o->eo[i]=(c->eo[t->ep[i]]+t->eo[i])%2; }
}
static void solvedCube(Cube*c){
  for(int i=0;i<8;i++){ c->cp[i]=i; c->co[i]=0; }
  for(int i=0;i<12;i++){ c->ep[i]=i; c->eo[i]=0; }
}
static int twistOf(const Cube*c){ int v=0; for(int i=6;i>=0;i--) v=v*3+c->co[i]; return v; }
static int flipOf(const Cube*c){ int v=0; for(int i=10;i>=0;i--) v=v*2+c->eo[i]; return v; }
static int CNK[13][13];
static int sliceOf(const Cube*c){ int v=0,k=0; for(int i=0;i<12;i++) if(c->ep[i]>=8){ v+=CNK[i][k+1]; k++; } return v; }
static int FACT[13];
static int permRank(const int8_t*p,int off,int n,int sub){
  int v=0; unsigned seen=0;
  for(int i=0;i<n;i++){ int x=p[off+i]-sub; int digit=x-__builtin_popcount(seen&((1u<<x)-1)); v+=digit*FACT[n-1-i]; seen|=1u<<x; }
  return v;
}
static void unperm(int v,int n,int8_t*out){
  int avail[12]; for(int i=0;i<n;i++) avail[i]=i;
  for(int i=n-1;i>=0;i--){ int d=v/FACT[i]; v-=d*FACT[i]; out[n-1-i]=avail[d]; for(int j=d;j<n-1;j++) avail[j]=avail[j+1]; }
}
static void unrankSlice(int v,int*pos){
  int rem=v;
  for(int k=4;k>=1;k--){ int p=k-1; while(CNK[p+1][k]<=rem) p++; pos[4-k]=p; rem-=CNK[p][k]; }
  // pos currently descending by construction order; sort ascending
  for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) if(pos[j]<pos[i]){ int t=pos[i]; pos[i]=pos[j]; pos[j]=t; }
}

// ---- Tables ----
static int32_t *TWIST_M,*FLIP_M,*SLICE_M,*CORN_M,*UDEDGE_M,*SLICEP_M;
static uint8_t *CP_P,*UD_P,*CP18_P,*CP_G1,*ADJ_P; static int CP_G1_DROP=1;
static uint8_t *TS_P,*FS_P,*TF_P,*CP_PDB; // CP_PDB: (cp,tw) 40320*2187
static int SLICE_SOLVED;
#define EPDB_RANKS 665280
#define EPDB_STATES (EPDB_RANKS*64)
typedef struct { int tracked[6]; uint8_t*dist; int start; } EPDB;
static int32_t* EPDB_PT; static uint8_t* EPDB_FM;
static EPDB EPDB_A, EPDB_B;
static int EPDB_W6[6] = {55440,5040,504,56,7,1}; // 11*10*9*8*7=55440? recompute below
static int epdbRankPos6(const int*p){
  int rank=0;
  for(int i=0;i<6;i++){ int d=p[i]; for(int j=0;j<i;j++) if(p[j]<p[i]) d--; rank+=d*EPDB_W6[i]; }
  return rank;
}
static void epdbUnrankPos6(int rank,int*p){
  int avail[12]; for(int i=0;i<12;i++) avail[i]=i;
  for(int i=0;i<6;i++){ int d=rank/EPDB_W6[i]; rank-=d*EPDB_W6[i]; p[i]=avail[d]; for(int j=d;j<11;j++) avail[j]=avail[j+1]; }
}

static void buildMoveTables(void){
  // weights for 6-permutation rank: W[i] = P(11-i, 5-i) = (11-i)!/(6-i)!
  // i=0: 11!/6!=55440, i=1:10!/5!=30240? check: P(10,4)=5040... use formula:
  for(int i=0;i<6;i++){ int w=1; for(int k=0;k<5-i;k++) w*=(11-i-k); EPDB_W6[i]=w; }
  TWIST_M=malloc(2187*18*4); FLIP_M=malloc(2048*18*4); SLICE_M=malloc(495*18*4); CORN_M=malloc(40320*18*4);
  Cube rep,out;
  for(int i=0;i<2187;i++){ solvedCube(&rep); int v=i,s=0; for(int k=0;k<7;k++){ rep.co[k]=v%3; s+=rep.co[k]; v/=3; } rep.co[7]=(3-(s%3))%3;
    for(int m=0;m<18;m++){ applyT(&rep,&MOVES_T[m],&out); TWIST_M[i*18+m]=twistOf(&out); } }
  for(int i=0;i<2048;i++){ solvedCube(&rep); int s=0; for(int k=0;k<11;k++){ rep.eo[k]=(i>>k)&1; s+=rep.eo[k]; } rep.eo[11]=s%2;
    for(int m=0;m<18;m++){ applyT(&rep,&MOVES_T[m],&out); FLIP_M[i*18+m]=flipOf(&out); } }
  for(int i=0;i<495;i++){ solvedCube(&rep); int pos[4]; unrankSlice(i,pos); int used[12]={0}; for(int k=0;k<4;k++) used[pos[k]]=1;
    int s=8,u=0; for(int p=0;p<12;p++) rep.ep[p]=used[p]?s++:u++;
    for(int m=0;m<18;m++){ applyT(&rep,&MOVES_T[m],&out); SLICE_M[i*18+m]=sliceOf(&out); } }
  for(int i=0;i<40320;i++){ int8_t rp[8]; unperm(i,8,rp);
    for(int m=0;m<18;m++){ int8_t tmp[8]; for(int k=0;k<8;k++) tmp[k]=rp[MOVES_T[m].cp[k]]; CORN_M[i*18+m]=permRank(tmp,0,8,0); } }
  Cube sc; solvedCube(&sc); SLICE_SOLVED=sliceOf(&sc);
}
static const int G1MOVES[10]={0,1,2,9,10,11,4,13,7,16};
static uint8_t* bfsPairM(int n1,const int32_t*t1,int n2,const int32_t*t2,const int*moves,int nmoves,int s1,int s2){
  uint8_t*dist=malloc((size_t)n1*n2); memset(dist,255,(size_t)n1*n2);
  int32_t*frontier=malloc((size_t)n1*n2*4),*next=malloc((size_t)n1*n2*4);
  int start=s1*n2+s2; dist[start]=0; frontier[0]=start; int fn=1,d=0;
  while(fn){ d++; int nn=0;
    for(int i=0;i<fn;i++){ int s=frontier[i]; int a=s/n2,b=s%n2;
      for(int mi=0;mi<nmoves;mi++){ int m=moves[mi]; int ns=t1[a*18+m]*n2+t2[b*18+m]; if(dist[ns]==255){ dist[ns]=d; next[nn++]=ns; } } }
    int32_t*tmp=frontier; frontier=next; next=tmp; fn=nn;
  }
  free(frontier); free(next);
  return dist;
}
static int EPDB_TRANS_BUILT=0;
static void buildEPDBTrans(void){
  if(EPDB_TRANS_BUILT) return; EPDB_TRANS_BUILT=1;
  int32_t*rankOfPack=malloc(2985984*4); for(int i=0;i<2985984;i++) rankOfPack[i]=-1;
  int8_t*posOfRank=malloc(EPDB_RANKS*6);
  for(int r=0;r<EPDB_RANKS;r++){ int p[6]; epdbUnrankPos6(r,p); int pack=0;
    for(int i=5;i>=0;i--){ posOfRank[r*6+i]=p[i]; pack=pack*12+p[i]; } rankOfPack[pack]=r; }
  EPDB_PT=malloc(EPDB_RANKS*18*4); EPDB_FM=malloc(EPDB_RANKS*18);
  int invEp[18][12];
  for(int m=0;m<18;m++) for(int i=0;i<12;i++) invEp[m][MOVES_T[m].ep[i]]=i;
  for(int r=0;r<EPDB_RANKS;r++) for(int m=0;m<18;m++){
    int pack=0,mask=0;
    for(int i=5;i>=0;i--){ int np=invEp[m][posOfRank[r*6+i]]; pack=pack*12+np; if(MOVES_T[m].eo[np]) mask|=1<<i; }
    EPDB_PT[r*18+m]=rankOfPack[pack]; EPDB_FM[r*18+m]=mask;
  }
  free(rankOfPack); free(posOfRank);
}
static void buildEPDB(EPDB*pdb,const int*tracked){
  for(int i=0;i<6;i++) pdb->tracked[i]=tracked[i];
  buildEPDBTrans();
  pdb->dist=malloc(EPDB_STATES); memset(pdb->dist,255,EPDB_STATES);
  pdb->start=epdbRankPos6(tracked)*64;
  pdb->dist[pdb->start]=0;
  uint64_t*vis=calloc(EPDB_RANKS,8);
  uint64_t*cur=calloc(EPDB_RANKS,8);
  uint64_t*nxt=calloc(EPDB_RANKS,8);
  int pr0=epdbRankPos6(tracked);
  vis[pr0]=1; cur[pr0]=1;
  for(int d=0;;d++){
    memset(nxt,0,EPDB_RANKS*8);
    for(int pr=0;pr<EPDB_RANKS;pr++){
      uint64_t cm=cur[pr];
      if(!cm) continue;
      const int32_t*pt=&EPDB_PT[pr*18]; const uint8_t*fm=&EPDB_FM[pr*18];
      for(int m=0;m<18;m++){
        uint64_t x=cm; int k=fm[m];
        if(k&1) x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);
        if(k&2) x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);
        if(k&4) x=((x&0x0F0F0F0F0F0F0F0FULL)<<4)|((x>>4)&0x0F0F0F0F0F0F0F0FULL);
        if(k&8) x=((x&0x00FF00FF00FF00FFULL)<<8)|((x>>8)&0x00FF00FF00FF00FFULL);
        if(k&16) x=((x&0x0000FFFF0000FFFFULL)<<16)|((x>>16)&0x0000FFFF0000FFFFULL);
        if(k&32) x=(x<<32)|(x>>32);
        nxt[pt[m]]|=x;
      }
    }
    int any=0;
    for(int pr=0;pr<EPDB_RANKS;pr++){
      uint64_t nb=nxt[pr]&~vis[pr];
      cur[pr]=nb;
      if(nb){ any=1; vis[pr]|=nxt[pr];
        uint64_t word=nb;
        while(word){ int b=__builtin_ctzll(word); word&=word-1; pdb->dist[pr*64+b]=d+1; }
      }
    }
    if(!any) break;
  }
  free(vis); free(cur); free(nxt);
}
static int epdbCoord(const EPDB*pdb,const Cube*c){
  int posOf[12]; for(int i=0;i<12;i++) posOf[c->ep[i]]=i;
  int p[6],ori=0;
  for(int i=0;i<6;i++){ p[i]=posOf[pdb->tracked[i]]; if(c->eo[p[i]]) ori|=1<<i; }
  return epdbRankPos6(p)*64+ori;
}
static inline int epdbStep(const EPDB*pdb,int coord,int m){
  int base=(coord/64)*18+m;
  return EPDB_PT[base]*64+((coord%64)^EPDB_FM[base]);
}
static inline int hFull2(int cp,int ea,int eb,int a){
  int d=CP18_P[cp]; if(d>a)a=d;
  int adj=ADJ_P[cp]; if(adj>a)a=adj;
  int e=EPDB_A.dist[ea]; if(e>a)a=e;
  int f=EPDB_B.dist[eb]; if(f>a)a=f;
  return a;
}
static inline int hFull(int cp,int tw,int fl,int sl,int ea,int eb){
  int a=TS_P[tw*495+sl]; int b=FS_P[fl*495+sl]; if(b>a)a=b; int c=TF_P[tw*2048+fl]; if(c>a)a=c;
  return hFull2(cp,ea,eb,a);
}


// ---- G1 (phase-2) tables ----
static void buildG1Tables(void){
  UDEDGE_M=malloc(40320*18*4); SLICEP_M=malloc(24*18*4);
  for(int i=0;i<40320*18;i++) UDEDGE_M[i]=-1;
  for(int i=0;i<24*18;i++) SLICEP_M[i]=-1;
  for(int i=0;i<40320;i++){ int8_t rp[8]; unperm(i,8,rp);
    for(int mi=0;mi<10;mi++){ int m=G1MOVES[mi]; int8_t tmp[8]; for(int k=0;k<8;k++) tmp[k]=rp[MOVES_T[m].ep[k]]; UDEDGE_M[i*18+m]=permRank(tmp,0,8,0); } }
  for(int i=0;i<24;i++){ int8_t rp[4]; unperm(i,4,rp);
    for(int mi=0;mi<10;mi++){ int m=G1MOVES[mi]; int8_t tmp[4]; for(int k=0;k<4;k++) tmp[k]=rp[MOVES_T[m].ep[8+k]-8]; SLICEP_M[i*18+m]=permRank(tmp,0,4,0); } }
  CP_P=bfsPairM(40320,CORN_M,24,SLICEP_M,G1MOVES,10,0,0);
  UD_P=bfsPairM(40320,UDEDGE_M,24,SLICEP_M,G1MOVES,10,0,0);
  // CP18_P and CP_G1 via BFS single
  CP18_P=malloc(40320); memset(CP18_P,255,40320); CP18_P[0]=0;
  { int32_t*fr=malloc(40320*4),*nx=malloc(40320*4); fr[0]=0; int fn=1,d=0;
    while(fn){ d++; int nn=0; for(int i=0;i<fn;i++){ int st=fr[i]; for(int m=0;m<18;m++){ int ns=CORN_M[st*18+m]; if(CP18_P[ns]==255){ CP18_P[ns]=d; nx[nn++]=ns; } } } int32_t*t=fr; fr=nx; nx=t; fn=nn; }
    free(fr); free(nx); }
  CP_G1=malloc(40320); memset(CP_G1,255,40320); CP_G1[0]=0;
  { int32_t*fr=malloc(40320*4),*nx=malloc(40320*4); fr[0]=0; int fn=1,d=0;
    while(fn){ d++; int nn=0; for(int i=0;i<fn;i++){ int st=fr[i]; for(int mi=0;mi<10;mi++){ int ns=CORN_M[st*18+G1MOVES[mi]]; if(CP_G1[ns]==255){ CP_G1[ns]=d; nx[nn++]=ns; } } } int32_t*t=fr; fr=nx; nx=t; fn=nn; }
    free(fr); free(nx); }
  CP_G1_DROP=0;
  for(int cp=0;cp<40320;cp++) for(int m=0;m<18;m++){ int dd=CP_G1[cp]-CP_G1[CORN_M[cp*18+m]]; if(dd>CP_G1_DROP) CP_G1_DROP=dd; }
  ADJ_P=malloc(40320);
  for(int cp=0;cp<40320;cp++) ADJ_P[cp]=(CP_G1[cp]+CP_G1_DROP-1)/CP_G1_DROP;
}
static inline int h1f(int tw,int fl,int sl){
  int a=TS_P[tw*495+sl]; int b=FS_P[fl*495+sl]; if(b>a)a=b; int c=TF_P[tw*2048+fl]; if(c>a)a=c; return a;
}
static inline int h2f(int cp,int ud,int sp){
  int a=CP_P[cp*24+sp]; int b=UD_P[ud*24+sp]; return a>b?a:b;
}
// MITM: G1 states within 8 moves of solved.
#define MITM_DEPTH 8
#define MITM_CAP (1<<23)
static uint64_t*MITM_KEY; static int32_t*MITM_VAL; static int MITM_SIZE=0;
static inline int invMoveC(int m){ int p=m%3; return (m/3)*3+(p==1?1:(p==0?2:0)); }
static inline int mitmSlot(uint64_t k){
  uint64_t h=(k*2654435761ULL)^(k>>33);
  int idx=(int)(h&(MITM_CAP-1));
  while(MITM_KEY[idx]!=UINT64_MAX&&MITM_KEY[idx]!=k) idx=(idx+1)&(MITM_CAP-1);
  return idx;
}
static inline int mitmGet(uint64_t k){ int i=mitmSlot(k); return MITM_KEY[i]==k?MITM_VAL[i]:-1; }
static void buildMITM(void){
  MITM_KEY=malloc((size_t)MITM_CAP*8); MITM_VAL=malloc((size_t)MITM_CAP*4);
  for(int i=0;i<MITM_CAP;i++) MITM_KEY[i]=UINT64_MAX;
  uint64_t*fr=malloc((size_t)6000000*8),*nx=malloc((size_t)6000000*8);
  int s0=mitmSlot(0); MITM_KEY[s0]=0; MITM_VAL[s0]=0; MITM_SIZE=1; fr[0]=0; int fn=1;
  for(int d=1;d<=MITM_DEPTH;d++){ int nn=0;
    for(int i=0;i<fn;i++){ uint64_t k=fr[i]; int sp=k%24; uint64_t tmp=(k-sp)/24; int ud=tmp%40320; int cp=(tmp-ud)/40320;
      for(int mi=0;mi<10;mi++){ int m=G1MOVES[mi];
        uint64_t nk=((uint64_t)CORN_M[cp*18+m]*40320+UDEDGE_M[ud*18+m])*24+SLICEP_M[sp*18+m];
        int idx=mitmSlot(nk);
        if(MITM_KEY[idx]==UINT64_MAX){ MITM_KEY[idx]=nk; MITM_VAL[idx]=d*32+invMoveC(m); MITM_SIZE++; nx[nn++]=nk; } } }
    uint64_t*t=fr; fr=nx; nx=t; fn=nn;
  }
  free(fr); free(nx);
}
static int mitmSolve(int cp,int ud,int sp,int*out){
  int v=mitmGet(((uint64_t)cp*40320+ud)*24+sp);
  if(v<0) return -1;
  int n=0,a=cp,b=ud,c=sp;
  while(v>=32){ int m=v%32; out[n++]=m; a=CORN_M[a*18+m]; b=UDEDGE_M[b*18+m]; c=SLICEP_M[c*18+m]; v=mitmGet(((uint64_t)a*40320+b)*24+c); }
  return n;
}
// Phase-2 cache (exact dist*32+move >=0, proven lb <0)
#define P2_CAP (1<<21)
static int32_t*P2_KEY1; static uint8_t*P2_KEY2; static int32_t*P2_VAL; static int P2_SIZE=0;
static inline int p2Slot(int k1,int k2){
  uint32_t h=(uint32_t)(k1*2654435761u)^((uint32_t)(k2+1)*40503u);
  int idx=(int)(h&(P2_CAP-1));
  while(P2_KEY1[idx]!=-1&&(P2_KEY1[idx]!=k1||P2_KEY2[idx]!=k2)) idx=(idx+1)&(P2_CAP-1);
  return idx;
}
static inline int p2Get(int cp,int ud,int sp,int*found){
  int k1=cp*40320+ud; int i=p2Slot(k1,sp);
  if(P2_KEY1[i]==k1&&P2_KEY2[i]==sp){ *found=1; return P2_VAL[i]; }
  *found=0; return 0;
}
static inline void p2Set(int cp,int ud,int sp,int v){
  int k1=cp*40320+ud; int i=p2Slot(k1,sp);
  if(P2_KEY1[i]==-1){ if(P2_SIZE>=3000000) return; P2_KEY1[i]=k1; P2_KEY2[i]=sp; P2_SIZE++; }
  P2_VAL[i]=v;
}
static void initP2(void){
  P2_KEY1=malloc((size_t)P2_CAP*4); P2_KEY2=malloc(P2_CAP); P2_VAL=malloc((size_t)P2_CAP*4);
  for(int i=0;i<P2_CAP;i++) P2_KEY1[i]=-1;
}
static int p2ExactSolve(int cp,int ud,int sp,int*out){
  int found; int v=p2Get(cp,ud,sp,&found);
  if(!found||v<0) return -1;
  int n=0,a=cp,b=ud,c=sp;
  while(v>=32){ int m=v%32; out[n++]=m; a=CORN_M[a*18+m]; b=UDEDGE_M[b*18+m]; c=SLICEP_M[c*18+m];
    v=p2Get(a,b,c,&found);
    if(!found||v<0){ int t=mitmSolve(a,b,c,out+n); if(t<0) return -1; return n+t; } }
  return n;
}

// ---- Search ----
static uint64_t nodes=0; static uint64_t p1Nodes=0,p2Nodes=0,p2Attempts=0,p2Cuts=0,p2Solves=0;
static int cut=0;
static int pathArr[32];
static int solArr[32]; static int solLen=-1;
static inline int axisOk(int m,int pf,int ppf){
  if(pf<0) return 1;
  int f=m/3;
  if(f==pf) return 0;
  if(f%3==pf%3 && ppf>=0 && ppf%3==f%3) return 0;
  return 1;
}
static int initialized=0;
static void initAll(void){
  if(initialized) return; initialized=1;
  for(int n=0;n<=12;n++) for(int k=0;k<=12;k++) CNK[n][k]=(k==0||k==n)?(k<=n?1:0):(k<n?CNK[n-1][k-1]+CNK[n-1][k]:0);
  FACT[0]=1; for(int i=1;i<13;i++) FACT[i]=FACT[i-1]*i;
  Cube idt; solvedCube(&idt);
  for(int f=0;f<6;f++){ Cube t=idt; Cube basic; 
    for(int i=0;i<8;i++){ basic.cp[i]=BASIC_CP[f][i]; basic.co[i]=BASIC_CO[f][i]; }
    for(int i=0;i<12;i++){ basic.ep[i]=BASIC_EP[f][i]; basic.eo[i]=BASIC_EO[f][i]; }
    for(int p=0;p<3;p++){ Cube nt; composeT(&t,&basic,&nt); t=nt; MOVES_T[f*3+p]=t; } }
  buildMoveTables();
  { int all18[18]; for(int i=0;i<18;i++) all18[i]=i;
    TS_P=bfsPairM(2187,TWIST_M,495,SLICE_M,all18,18,0,SLICE_SOLVED);
    FS_P=bfsPairM(2048,FLIP_M,495,SLICE_M,all18,18,0,SLICE_SOLVED);
    TF_P=bfsPairM(2187,TWIST_M,2048,FLIP_M,all18,18,0,0); }
  buildG1Tables();
  buildMITM();
  initP2();
  int tA[6]={0,1,2,3,4,5}; int tB[6]={6,7,8,9,10,11};
  buildEPDB(&EPDB_A,tA);
  buildEPDB(&EPDB_B,tB);
}


// ---- Phase 2 ----
static int p2Cut=0;
static int p2Path[32];
static int p2DFS(int cp,int ud,int sp,int depth,int bound,int pf,int ppf,uint64_t limit,int*out){
  if(nodes>=limit){ p2Cut=1; return -1; }
  nodes++; p2Nodes++;
  if(cp==0&&ud==0&&sp==0){ for(int i=0;i<depth;i++) out[i]=p2Path[i]; return depth; }
  int rem=bound-depth;
  int found; int ex=p2Get(cp,ud,sp,&found);
  if(found&&ex>=0){
    int d=ex/32;
    if(d>rem) return -1;
    int tail[32]; int tn=p2ExactSolve(cp,ud,sp,tail);
    if(tn>=0&&tn<=rem){ for(int i=0;i<depth;i++) out[i]=p2Path[i]; for(int i=0;i<tn;i++) out[depth+i]=tail[i]; return depth+tn; }
    return -1;
  }
  int lb=h2f(cp,ud,sp);
  if(found&&-ex>lb) lb=-ex;
  if(lb>rem) return -1;
  if(lb<=MITM_DEPTH){
    int tail[32]; int tn=mitmSolve(cp,ud,sp,tail);
    if(tn>=0){ if(tn<=rem){ for(int i=0;i<depth;i++) out[i]=p2Path[i]; for(int i=0;i<tn;i++) out[depth+i]=tail[i]; return depth+tn; } return -1; }
  }
  int K[10][5]; int nk=0;
  for(int mi=0;mi<10;mi++){ int m=G1MOVES[mi];
    if(!axisOk(m,pf,ppf)) continue;
    int ncp=CORN_M[cp*18+m],nud=UDEDGE_M[ud*18+m],nsp=SLICEP_M[sp*18+m];
    int hh=h2f(ncp,nud,nsp);
    if(depth+1+hh>bound) continue;
    K[nk][0]=hh; K[nk][1]=m; K[nk][2]=ncp; K[nk][3]=nud; K[nk][4]=nsp; nk++;
  }
  for(int i=1;i<nk;i++){ int row[5]; for(int q=0;q<5;q++) row[q]=K[i][q]; int j=i-1;
    while(j>=0&&K[j][0]>row[0]){ for(int q=0;q<5;q++) K[j+1][q]=K[j][q]; j--; }
    for(int q=0;q<5;q++) K[j+1][q]=row[q]; }
  for(int i=0;i<nk;i++){
    p2Path[depth]=K[i][1];
    int r=p2DFS(K[i][2],K[i][3],K[i][4],depth+1,bound,K[i][1]/3,pf,limit,out);
    if(r>=0){
      int tailLen=r-depth;
      if(tailLen==lb) p2Set(cp,ud,sp,tailLen*32+K[i][1]);
      return r;
    }
    if(p2Cut) return -1;
  }
  { int f2; int cur=p2Get(cp,ud,sp,&f2);
    if(!f2||(cur<0&&rem+1>-cur)) p2Set(cp,ud,sp,-(rem+1)); }
  return -1;
}
static int phase2Solve(int cp,int ud,int sp,int maxLen,uint64_t cap,int*out,int*cutOut){
  int B=maxLen<20?maxLen:20;
  int lb=h2f(cp,ud,sp);
  int found; int ex=p2Get(cp,ud,sp,&found);
  *cutOut=0;
  if(found&&ex>=0){ int t=p2ExactSolve(cp,ud,sp,out); return (t>=0&&t<=B)?t:-1; }
  if(found&&-ex>lb) lb=-ex;
  if(lb>B) return -1;
  if(lb<=MITM_DEPTH){ int t=mitmSolve(cp,ud,sp,out); if(t>=0) return t<=B?t:-1; }
  uint64_t limit=nodes+cap;
  for(int b=lb;b<=B;b++){
    p2Cut=0;
    int r=p2DFS(cp,ud,sp,0,b,-1,-1,limit,out);
    if(r>=0) return r;
    if(p2Cut){ *cutOut=1; return -1; }
  }
  return -1;
}
// ---- Phase 1 + two-phase driver ----
static int8_t EP_STACK[18][12]; static int8_t EO_STACK[18][12];
static int TP_bestLen; static int TP_best[32];
static uint64_t TP_limit; static int TP_cut, TP_truncated, TP_p2cut;
#define COLLECT_CAP 400000
typedef struct { int lb; int cp,ud,sp; int8_t path[16]; } Endpoint;
static Endpoint collectArr[COLLECT_CAP]; static int collectN;
static int p1Path[18];
static void p1DFS(int tw,int fl,int sl,int cp,int ea,int eb,int depth,int d1,int pf,int ppf){
  if(nodes>=TP_limit){ TP_cut=1; return; }
  nodes++;
  int h=h1f(tw,fl,sl);
  if(depth+h>d1) return;
  if(depth+hFull2(cp,ea,eb,h)>=TP_bestLen) return;
  if(depth==d1){
    if(h==0){
      if(collectN>=COLLECT_CAP){ TP_truncated=1; return; }
      Endpoint*e=&collectArr[collectN++];
      e->cp=cp; e->ud=permRank(EP_STACK[depth],0,8,0); e->sp=permRank(EP_STACK[depth],8,4,8);
      e->lb=h2f(e->cp,e->ud,e->sp);
      for(int i=0;i<depth;i++) e->path[i]=p1Path[i];
    }
    return;
  }
  int K[18][9]; int nk=0;
  for(int m=0;m<18;m++){
    if(!axisOk(m,pf,ppf)) continue;
    int ntw=TWIST_M[tw*18+m],nfl=FLIP_M[fl*18+m],nsl=SLICE_M[sl*18+m],ncp=CORN_M[cp*18+m];
    int hh=h1f(ntw,nfl,nsl);
    if(depth+1+hh>d1) continue;
    int nea=epdbStep(&EPDB_A,ea,m), neb=epdbStep(&EPDB_B,eb,m);
    if(depth+1+hFull2(ncp,nea,neb,hh)>=TP_bestLen) continue;
    K[nk][0]=hh; K[nk][1]=m; K[nk][2]=ntw; K[nk][3]=nfl; K[nk][4]=nsl; K[nk][5]=ncp; K[nk][6]=nea; K[nk][7]=neb; nk++;
  }
  for(int i=1;i<nk;i++){ int row[9]; for(int q=0;q<9;q++) row[q]=K[i][q]; int j=i-1;
    while(j>=0&&K[j][0]>row[0]){ for(int q=0;q<9;q++) K[j+1][q]=K[j][q]; j--; }
    for(int q=0;q<9;q++) K[j+1][q]=row[q]; }
  for(int i=0;i<nk;i++){
    int m=K[i][1];
    for(int k=0;k<12;k++){ EP_STACK[depth+1][k]=EP_STACK[depth][MOVES_T[m].ep[k]]; EO_STACK[depth+1][k]=EO_STACK[depth][MOVES_T[m].ep[k]]^MOVES_T[m].eo[k]; }
    p1Path[depth]=m;
    p1DFS(K[i][2],K[i][3],K[i][4],K[i][5],K[i][6],K[i][7],depth+1,d1,m/3,pf);
    if(TP_cut) return;
  }
}
static int cmpEndpointKey(const void*a,const void*b){
  const Endpoint*x=a,*y=b;
  uint64_t kx=((uint64_t)x->cp*40320+x->ud)*24+x->sp;
  uint64_t ky=((uint64_t)y->cp*40320+y->ud)*24+y->sp;
  return kx<ky?-1:(kx>ky?1:0);
}
static int simplifyC(int*seq,int n,int*out){
  // merge same-face neighbours and opposite-face sandwiches, repeatedly
  int a[40]; for(int i=0;i<n;i++) a[i]=seq[i];
  int len=n;
  int changed=1;
  while(changed){
    changed=0;
    int o[40]; int on=0;
    for(int i=0;i<len;i++){
      int m=a[i]; int f=m/3;
      if(on>0&&o[on-1]/3==f){
        int v=((o[on-1]%3+1)+(m%3+1))%4; on--;
        if(v) o[on++]=f*3+(v==1?0:(v==2?1:2));
        changed=1;
      } else o[on++]=m;
    }
    len=on; for(int i=0;i<len;i++) a[i]=o[i];
    for(int i=0;i+2<len;i++){
      int f0=a[i]/3,f1=a[i+1]/3,f2=a[i+2]/3;
      if(f0==f2&&f1!=f0&&f1%3==f0%3){
        int v=((a[i]%3+1)+(a[i+2]%3+1))%4;
        int mid=a[i+1];
        int o[40]; int on=0;
        for(int k=0;k<i;k++) o[on++]=a[k];
        if(v) o[on++]=f0*3+(v==1?0:(v==2?1:2));
        o[on++]=mid;
        for(int k=i+3;k<len;k++) o[on++]=a[k];
        len=on; for(int k=0;k<len;k++) a[k]=o[k];
        changed=1; break;
      }
    }
  }
  for(int i=0;i<len;i++) out[i]=a[i];
  return len;
}
static int verifySeq(const Cube*c,const int*seq,int n){
  Cube cur=*c,out;
  for(int i=0;i<n;i++){ applyT(&cur,&MOVES_T[seq[i]],&out); cur=out; }
  for(int i=0;i<8;i++) if(cur.cp[i]!=i||cur.co[i]!=0) return 0;
  for(int i=0;i<12;i++) if(cur.ep[i]!=i||cur.eo[i]!=0) return 0;
  return 1;
}
// Two-phase search: find solution shorter than bestLenIn. Writes solution to
// outSol (moves), returns its length or -1. *exhausted=1 when proven optimal
// (no shorter solution exists). Budget counts all search nodes.
static uint64_t solveTwoPhase(const Cube*c,int bestLenIn,uint64_t budget,int*outSol,int*outLen,int*exhausted){
  uint64_t start=nodes;
  TP_limit=nodes+budget; TP_cut=0; TP_truncated=0; TP_p2cut=0;
  TP_bestLen=bestLenIn; *outLen=-1; *exhausted=0;
  int tw0=twistOf(c),fl0=flipOf(c),sl0=sliceOf(c),cp0=permRank(c->cp,0,8,0);
  int ea0=epdbCoord(&EPDB_A,c),eb0=epdbCoord(&EPDB_B,c);
  int h0=h1f(tw0,fl0,sl0);
  if(hFull(cp0,tw0,fl0,sl0,ea0,eb0)>=TP_bestLen){ *exhausted=1; return 0; }
  int d1=h0;
  for(;d1<=16;d1++){
    if(d1>=TP_bestLen) break;
    if(nodes>=TP_limit){ TP_cut=1; break; }
    collectN=0;
    for(int k=0;k<12;k++){ EP_STACK[0][k]=c->ep[k]; EO_STACK[0][k]=c->eo[k]; }
    p1DFS(tw0,fl0,sl0,cp0,ea0,eb0,0,d1,-1,-1);
    if(TP_cut) break;
    // dedup endpoints by G1 state, then process by increasing lb
    qsort(collectArr,collectN,sizeof(Endpoint),cmpEndpointKey);
    int un=0;
    for(int i=0;i<collectN;i++){
      if(i>0&&collectArr[i].cp==collectArr[un-1].cp&&collectArr[i].ud==collectArr[un-1].ud&&collectArr[i].sp==collectArr[un-1].sp) continue;
      collectArr[un++]=collectArr[i];
    }
    collectN=un;
    for(int lb=0;lb<=20;lb++){
      if(d1+lb>=TP_bestLen) break;
      for(int i=0;i<collectN;i++){
        Endpoint*e=&collectArr[i];
        if(e->lb!=lb) continue;
        if(nodes>=TP_limit){ TP_cut=1; break; }
        int sol2[32]; int p2c=0;
        uint64_t remain=TP_limit-nodes;
        int s2=phase2Solve(e->cp,e->ud,e->sp,TP_bestLen-1-d1,remain<3000000?remain:3000000,sol2,&p2c);
        if(p2c) TP_p2cut=1;
        if(s2<0) continue;
        int total[40]; int tn=0;
        for(int k=0;k<d1;k++) total[tn++]=e->path[k];
        for(int k=0;k<s2;k++) total[tn++]=sol2[k];
        int simp[40]; int sn=simplifyC(total,tn,simp);
        if(sn<TP_bestLen&&verifySeq(c,simp,sn)){
          TP_bestLen=sn; for(int k=0;k<sn;k++) TP_best[k]=simp[k];
        }
      }
      if(TP_cut) break;
    }
    if(TP_cut) break;
  }
  if(TP_bestLen<bestLenIn){ *outLen=TP_bestLen; for(int k=0;k<TP_bestLen;k++) outSol[k]=TP_best[k]; }
  if(!TP_cut&&!TP_truncated&&!TP_p2cut&&d1>=TP_bestLen) *exhausted=1;
  return nodes-start;
}


// ---- freestanding WASM shim ----
typedef unsigned long size_t2;
static unsigned char arena[430u*1024u*1024u];
// first-fit free-list malloc with coalescing; block header: size (incl header) | used flag in low bit
static int heapInit=0;
static void heapInitFn(void){ *(size_t2*)arena=sizeof(arena); heapInit=1; }
void* malloc(size_t2 n){
  if(!heapInit) heapInitFn();
  n=((n+15)&~(size_t2)15)+16;
  unsigned char*p=arena;
  while(p<arena+sizeof(arena)){
    size_t2 sz=*(size_t2*)p; size_t2 real=sz&~(size_t2)1;
    if(!(sz&1)&&real>=n){
      if(real>=n+32){ *(size_t2*)(p+n)=real-n; *(size_t2*)p=n|1; }
      else *(size_t2*)p=sz|1;
      return p+16;
    }
    p+=real;
  }
  return 0;
}
void free(void*ptr){
  if(!ptr) return;
  unsigned char*p=(unsigned char*)ptr-16;
  *(size_t2*)p&=~(size_t2)1;
  // coalesce forward
  unsigned char*q=arena;
  while(q<arena+sizeof(arena)){
    size_t2 sz=*(size_t2*)q; size_t2 real=sz&~(size_t2)1;
    unsigned char*nx=q+real;
    if(!(sz&1)&&nx<arena+sizeof(arena)&&!(*(size_t2*)nx&1)){ *(size_t2*)q=real+(*(size_t2*)nx&~(size_t2)1); continue; }
    q=nx;
  }
}
void* calloc(size_t2 n,size_t2 s){ void*p=malloc(n*s); unsigned char*c=p; for(size_t2 i=0;i<n*s;i++) c[i]=0; return p; }
void* memset(void*d,int v,size_t2 n){ unsigned char*c=d; for(size_t2 i=0;i<n;i++) c[i]=(unsigned char)v; return d; }
void* memcpy(void*d,const void*s,size_t2 n){ unsigned char*dd=d; const unsigned char*ss=s; for(size_t2 i=0;i<n;i++) dd[i]=ss[i]; return d; }
int memcmp(const void*a,const void*b,size_t2 n){ const unsigned char*x=a,*y=b; for(size_t2 i=0;i<n;i++){ if(x[i]!=y[i]) return x[i]-y[i]; } return 0; }
size_t2 strlen(const char*s){ size_t2 n=0; while(s[n]) n++; return n; }
int strcmp(const char*a,const char*b){ while(*a&&*a==*b){a++;b++;} return (unsigned char)*a-(unsigned char)*b; }
// simple quicksort
static void qswap(char*a,char*b,size_t2 n){ for(size_t2 i=0;i<n;i++){ char t=a[i]; a[i]=b[i]; b[i]=t; } }
void qsort(void*base,size_t2 nmemb,size_t2 size,int(*cmp)(const void*,const void*)){
  if(nmemb<2) return;
  char*b=(char*)base;
  size_t2 piv=nmemb/2;
  qswap(b,b+piv*size,size);
  size_t2 lo=1;
  for(size_t2 i=1;i<nmemb;i++){ if(cmp(b+i*size,b)<0){ qswap(b+i*size,b+lo*size,size); lo++; } }
  qswap(b,b+(lo-1)*size,size);
  qsort(b,lo-1,size,cmp);
  qsort(b+lo*size,nmemb-lo,size,cmp);
}



// ---- Resumable streaming two-phase sessions (build4) ----
// One session per (cube, variant). Phase-1 DFS uses an explicit stack so a
// step can pause mid-level and resume without re-enumerating. Endpoints are
// bucketed by phase-2 lower bound and processed lowest-first; phase-2 cuts
// go to a retry queue with escalating caps. All limits are node counts.
#define TP_MAX_SESSIONS 128
#define TP_DEDUP_CAP (1<<17)
#define TP_POOL_CAP 4096
#define TP_RETRY_CAP 2048
typedef struct { int cp,ud,sp; int lb; int d1; int stage; int next; int8_t path[16]; } EpNode;
typedef struct { int tw,fl,sl,cp,ea,eb,depth,pf,ppf,nk,ci,hf; int K[18][9]; } TpFrame;
typedef struct {
  int active, done, exhausted, truncated, improved;
  Cube cube; int bestLen; int best[32];
  int tw0,fl0,sl0,cp0,ea0,eb0,lb0,d1;
  int minPotential; int endpointsSeen;
  TpFrame stack[20]; int sp;
  int8_t epStack[20][12]; int8_t eoStack[20][12]; int p1Path[20];
  int32_t* dedupKey; int8_t* dedupD1; int dedupN;
  EpNode* pool; int poolN, freeHead;
  int bucketHead[21]; int bucketPending;
  EpNode* retry; int retryHead, retryTail;
} TpSession;
static TpSession TP_SESS[TP_MAX_SESSIONS];
static int tpDedupSeen(TpSession*s,int key,int d1){
  int idx=(int)(((uint32_t)key*2654435761u)>>(32-17))&(TP_DEDUP_CAP-1);
  while(1){
    int32_t k=s->dedupKey[idx];
    if(k==0){ s->dedupKey[idx]=key+1; s->dedupD1[idx]=(int8_t)d1; s->dedupN++;
      if(s->dedupN>TP_DEDUP_CAP*7/8){ for(int i=0;i<TP_DEDUP_CAP;i++) s->dedupKey[i]=0; s->dedupN=0; s->truncated=1; }
      return 0; }
    if(k==key+1) return s->dedupD1[idx]<=d1;
    idx=(idx+1)&(TP_DEDUP_CAP-1);
  }
}
static EpNode* tpAlloc(TpSession*s){
  if(s->freeHead>=0){ EpNode*n=&s->pool[s->freeHead]; s->freeHead=n->next; return n; }
  if(s->poolN>=TP_POOL_CAP) return 0;
  return &s->pool[s->poolN++];
}
static void tpFree(TpSession*s,EpNode*n){ n->next=s->freeHead; s->freeHead=(int)(n-s->pool); }
static void tpAccept(TpSession*s,int*seq,int n){
  int simp[40]; int sn=simplifyC(seq,n,simp);
  if(sn<s->bestLen&&verifySeq(&s->cube,simp,sn)){
    s->bestLen=sn; for(int i=0;i<sn;i++) s->best[i]=simp[i]; s->improved=1;
  }
}
static void tpRunPhase2(TpSession*s,EpNode*e,uint64_t limit){
  int maxLen=s->bestLen-1-e->d1;
  if(maxLen<e->lb) return;
  static const int caps[3]={120000,500000,2000000};
  uint64_t remain=limit>nodes?limit-nodes:0;
  uint64_t cap=(uint64_t)caps[e->stage<2?e->stage:2];
  if(cap>remain) cap=remain;
  int sol2[32]; int cut=0;
  p2Attempts++;
  int s2=phase2Solve(e->cp,e->ud,e->sp,maxLen,cap,sol2,&cut);
  if(cut) p2Cuts++;
  if(s2>=0){ p2Solves++;
    int total[48]; int tn=0;
    for(int i=0;i<e->d1;i++) total[tn++]=e->path[i];
    for(int i=0;i<s2;i++) total[tn++]=sol2[i];
    tpAccept(s,total,tn);
  } else if(cut){
    if(e->stage>=2){ s->truncated=1; return; }
    if(s->retryTail-s->retryHead>=TP_RETRY_CAP){ s->truncated=1; return; }
    if(s->retryTail>=TP_RETRY_CAP){ int live=s->retryTail-s->retryHead; for(int i=0;i<live;i++) s->retry[i]=s->retry[s->retryHead+i]; s->retryHead=0; s->retryTail=live; }
    EpNode*r=&s->retry[s->retryTail++]; *r=*e; r->stage=e->stage+1;
  }
}
static int tpLowestBucket(TpSession*s){
  for(int lb=0;lb<=20;lb++) if(s->bucketHead[lb]>=0&&s->d1+lb<s->bestLen) return lb;
  return -1;
}
static void tpProcessBucket(TpSession*s,int lb,uint64_t limit){
  while(s->bucketHead[lb]>=0){
    if(nodes+3000>limit) return;
    EpNode*e=&s->pool[s->bucketHead[lb]];
    s->bucketHead[lb]=e->next; s->bucketPending--;
    EpNode tmp=*e; tpFree(s,e);
    tpRunPhase2(s,&tmp,limit);
  }
}
static void tpProcessRetries(TpSession*s,int maxN,uint64_t limit){
  int done=0;
  while(s->retryHead<s->retryTail&&done<maxN){
    if(nodes+3000>limit) return;
    EpNode tmp=s->retry[s->retryHead++];
    tpRunPhase2(s,&tmp,limit);
    done++;
  }
}
static void tpEndpoint(TpSession*s,TpFrame*f){
  int ud=permRank(s->epStack[f->depth],0,8,0);
  int sp=permRank(s->epStack[f->depth],8,4,8);
  int lb=h2f(f->cp,ud,sp);
  s->endpointsSeen++;
  if(f->depth+lb<s->minPotential) s->minPotential=f->depth+lb;
  int found; int ex=p2Get(f->cp,ud,sp,&found);
  if(found){ int clb=ex>=0?ex/32:-ex; if(clb>lb) lb=clb; }
  if(f->depth+lb>=s->bestLen) return;
  int key=f->cp*967680+ud*24+sp;
  if(tpDedupSeen(s,key,f->depth)) return;
  EpNode*e=tpAlloc(s);
  if(!e){ s->truncated=1; return; }
  e->cp=f->cp; e->ud=ud; e->sp=sp; e->lb=lb; e->d1=f->depth; e->stage=0;
  for(int i=0;i<f->depth;i++) e->path[i]=(int8_t)s->p1Path[i];
  int b=lb>20?20:lb;
  e->next=s->bucketHead[b]; s->bucketHead[b]=(int)(e-s->pool); s->bucketPending++;
}
static void tpPushRoot(TpSession*s){
  TpFrame*f=&s->stack[0];
  f->tw=s->tw0; f->fl=s->fl0; f->sl=s->sl0; f->cp=s->cp0; f->ea=s->ea0; f->eb=s->eb0;
  f->depth=0; f->pf=-1; f->ppf=-1; f->nk=0; f->ci=-1; f->hf=s->lb0;
  s->sp=1;
}
static void tpDfsStep(TpSession*s){
  TpFrame*f=&s->stack[s->sp-1];
  if(f->ci==-1){
    nodes++; p1Nodes++;
    int h=h1f(f->tw,f->fl,f->sl);
    if(f->depth+h>s->d1||f->depth+f->hf>=s->bestLen){ s->sp--; return; }
    if(f->depth==s->d1){
      if(h==0) tpEndpoint(s,f);
      s->sp--; return;
    }
    int nk=0;
    for(int m=0;m<18;m++){
      if(!axisOk(m,f->pf,f->ppf)) continue;
      int ntw=TWIST_M[f->tw*18+m],nfl=FLIP_M[f->fl*18+m],nsl=SLICE_M[f->sl*18+m],ncp=CORN_M[f->cp*18+m];
      int hh=h1f(ntw,nfl,nsl);
      if(f->depth+1+hh>s->d1) continue;
      int nea=epdbStep(&EPDB_A,f->ea,m), neb=epdbStep(&EPDB_B,f->eb,m);
      int hf=hFull2(ncp,nea,neb,hh);
      if(f->depth+1+hf>=s->bestLen) continue;
      f->K[nk][0]=hh; f->K[nk][1]=hf; f->K[nk][2]=m; f->K[nk][3]=ntw; f->K[nk][4]=nfl; f->K[nk][5]=nsl; f->K[nk][6]=ncp; f->K[nk][7]=nea; f->K[nk][8]=neb; nk++;
    }
    for(int i=1;i<nk;i++){ int row[9]; for(int q=0;q<9;q++) row[q]=f->K[i][q]; int j=i-1;
      while(j>=0&&(f->K[j][0]>row[0]||(f->K[j][0]==row[0]&&f->K[j][1]>row[1]))){ for(int q=0;q<9;q++) f->K[j+1][q]=f->K[j][q]; j--; }
      for(int q=0;q<9;q++) f->K[j+1][q]=row[q]; }
    f->nk=nk; f->ci=0;
    return;
  }
  if(f->ci<f->nk){
    int i=f->ci++;
    int m=f->K[i][2];
    for(int k=0;k<12;k++){ s->epStack[f->depth+1][k]=s->epStack[f->depth][MOVES_T[m].ep[k]]; s->eoStack[f->depth+1][k]=s->eoStack[f->depth][MOVES_T[m].ep[k]]^MOVES_T[m].eo[k]; }
    s->p1Path[f->depth]=m;
    TpFrame*c=&s->stack[s->sp++];
    c->tw=f->K[i][3]; c->fl=f->K[i][4]; c->sl=f->K[i][5]; c->cp=f->K[i][6]; c->ea=f->K[i][7]; c->eb=f->K[i][8];
    c->hf=f->K[i][1]; c->depth=f->depth+1; c->pf=m/3; c->ppf=f->pf; c->nk=0; c->ci=-1;
    return;
  }
  s->sp--;
}
static uint64_t tpStepRun(TpSession*s,uint64_t budget){
  uint64_t start=nodes; uint64_t limit=nodes+budget;
  while(nodes<limit&&!s->done){
    if(limit-nodes<3000) break;
    int lb=tpLowestBucket(s);
    if(lb>=0&&(s->bucketPending>=24||s->sp==0)){ tpProcessBucket(s,lb,limit); tpProcessRetries(s,4,limit); continue; }
    if(s->sp>0){ tpDfsStep(s); continue; }
    if(lb>=0){ tpProcessBucket(s,lb,limit); continue; }
    if(s->retryHead<s->retryTail){ tpProcessRetries(s,1,limit); continue; }
    s->d1++;
    if(s->d1>=s->bestLen){ s->done=1; s->exhausted=!s->truncated; break; }
    for(int i=0;i<=20;i++) s->bucketHead[i]=-1;
    s->bucketPending=0; s->poolN=0; s->freeHead=-1;
    tpPushRoot(s);
  }
  return nodes-start;
}
// ---- exports ----
static int inBuf[64]; static int outBuf[64];
__attribute__((export_name("getIn"))) int* getIn(void){ return inBuf; }
__attribute__((export_name("getOut"))) int* getOut(void){ return outBuf; }
__attribute__((export_name("init"))) void wasmInit(void){ initAll(); }
__attribute__((export_name("mitmSize"))) int wasmMitmSize(void){ return MITM_SIZE; }
// inBuf: cp[8] co[8] ep[12] eo[12]; returns outLen or -1; outBuf: [used_lo, used_hi, exhausted, moves...]
__attribute__((export_name("solveTP"))) int wasmSolveTP(int bestLen,int budget){
  Cube c; for(int i=0;i<8;i++){ c.cp[i]=(int8_t)inBuf[i]; c.co[i]=(int8_t)inBuf[8+i]; }
  for(int i=0;i<12;i++){ c.ep[i]=(int8_t)inBuf[16+i]; c.eo[i]=(int8_t)inBuf[28+i]; }
  int outSol[32]; int outLen=-1,ex=0;
  uint64_t used=solveTwoPhase(&c,bestLen,(uint64_t)(uint32_t)budget,outSol,&outLen,&ex);
  outBuf[0]=(int)(used&0xffffffff); outBuf[1]=(int)(used>>32); outBuf[2]=ex;
  for(int i=0;i<outLen&&i<32;i++) outBuf[3+i]=outSol[i];
  return outLen;
}

__attribute__((export_name("cubeLB"))) int wasmCubeLB(void){
  Cube c; for(int i=0;i<8;i++){ c.cp[i]=(int8_t)inBuf[i]; c.co[i]=(int8_t)inBuf[8+i]; }
  for(int i=0;i<12;i++){ c.ep[i]=(int8_t)inBuf[16+i]; c.eo[i]=(int8_t)inBuf[28+i]; }
  return hFull(permRank(c.cp,0,8,0),twistOf(&c),flipOf(&c),sliceOf(&c),epdbCoord(&EPDB_A,&c),epdbCoord(&EPDB_B,&c));
}
__attribute__((export_name("tpBegin"))) int wasmTpBegin(int idx,int bestLen){
  if(idx<0||idx>=TP_MAX_SESSIONS) return -1;
  TpSession*s=&TP_SESS[idx];
  if(!s->dedupKey){ s->dedupKey=malloc(TP_DEDUP_CAP*4); s->dedupD1=malloc(TP_DEDUP_CAP); s->pool=malloc(TP_POOL_CAP*sizeof(EpNode)); s->retry=malloc(TP_RETRY_CAP*sizeof(EpNode)); }
  for(int i=0;i<8;i++){ s->cube.cp[i]=(int8_t)inBuf[i]; s->cube.co[i]=(int8_t)inBuf[8+i]; }
  for(int i=0;i<12;i++){ s->cube.ep[i]=(int8_t)inBuf[16+i]; s->cube.eo[i]=(int8_t)inBuf[28+i]; }
  s->active=1; s->done=0; s->exhausted=0; s->truncated=0; s->improved=0;
  s->bestLen=bestLen>0?bestLen:99;
  s->tw0=twistOf(&s->cube); s->fl0=flipOf(&s->cube); s->sl0=sliceOf(&s->cube);
  s->cp0=permRank(s->cube.cp,0,8,0); s->ea0=epdbCoord(&EPDB_A,&s->cube); s->eb0=epdbCoord(&EPDB_B,&s->cube);
  s->lb0=hFull(s->cp0,s->tw0,s->fl0,s->sl0,s->ea0,s->eb0);
  s->d1=h1f(s->tw0,s->fl0,s->sl0);
  s->minPotential=99; s->endpointsSeen=0;
  for(int i=0;i<TP_DEDUP_CAP;i++) s->dedupKey[i]=0;
  s->dedupN=0; s->poolN=0; s->freeHead=-1; s->bucketPending=0; s->retryHead=0; s->retryTail=0;
  for(int i=0;i<=20;i++) s->bucketHead[i]=-1;
  for(int k=0;k<12;k++){ s->epStack[0][k]=s->cube.ep[k]; s->eoStack[0][k]=s->cube.eo[k]; }
  if(s->lb0>=s->bestLen){ s->done=1; s->exhausted=1; s->sp=0; }
  else tpPushRoot(s);
  return s->lb0;
}
__attribute__((export_name("tpUpdateBest"))) void wasmTpUpdateBest(int idx,int bestLen){
  if(idx<0||idx>=TP_MAX_SESSIONS) return;
  TpSession*s=&TP_SESS[idx];
  if(bestLen<s->bestLen) s->bestLen=bestLen;
}
__attribute__((export_name("tpStep"))) int wasmTpStep(int idx,int budget){
  if(idx<0||idx>=TP_MAX_SESSIONS) return -1;
  TpSession*s=&TP_SESS[idx];
  s->improved=0;
  uint64_t used=tpStepRun(s,(uint64_t)(uint32_t)budget);
  outBuf[0]=(int)(used&0xffffffff); outBuf[1]=(int)(used>>32); outBuf[2]=s->exhausted; outBuf[3]=s->bestLen; outBuf[4]=s->improved;
  outBuf[37]=s->d1; outBuf[38]=s->minPotential; outBuf[39]=s->endpointsSeen; outBuf[40]=s->done;
  if(s->improved) for(int i=0;i<s->bestLen&&i<32;i++) outBuf[5+i]=s->best[i];
  return s->bestLen;
}
__attribute__((export_name("getCounters"))) void wasmGetCounters(void){
  outBuf[0]=(int)(p1Nodes&0xffffffff); outBuf[1]=(int)(p1Nodes>>32);
  outBuf[2]=(int)(p2Nodes&0xffffffff); outBuf[3]=(int)(p2Nodes>>32);
  outBuf[4]=(int)(nodes&0xffffffff); outBuf[5]=(int)(nodes>>32);
  outBuf[6]=(int)p2Attempts; outBuf[7]=(int)p2Cuts; outBuf[8]=(int)p2Solves;
}
