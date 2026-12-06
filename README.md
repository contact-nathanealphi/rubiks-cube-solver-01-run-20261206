# Rubik's Cube Solver

Program ini membaca kubus Rubik 3x3 dalam format facelet 54 karakter
(urutan wajah U R F D L B) dari direktori input dan menulis urutan gerakan
penyelesaian untuk tiap kubus ke `solution.txt` di direktori output.
Gerakan ditulis dalam notasi standar (mis. `R U' F2`); kubus yang sudah
tersusun menghasilkan baris kosong, begitu pula masukan yang tidak valid.

## Strategi

Solver memakai pencarian dua fase ala Kociemba. Fase pertama mengantar
kubus ke subgrup G1 (orientasi sudut dan sisi benar, sisi slice di
tempatnya), fase kedua menyelesaikan di dalam G1. Setiap kubus dijalankan
dalam enam varian: tiga pelabelan ulang sumbu, masing-masing pada kubus
asli dan inversnya. Sesi pencarian bersifat resumable: enumerasi fase
pertama berjalan dengan stack eksplisit sehingga anggaran node dapat
dijeda dan dilanjutkan tanpa mengulang dari awal. Endpoint fase pertama
dikelompokkan menurut batas bawah fase kedua dan diproses dari yang
terkecil; penutupan fase kedua memakai IDA* dengan tabel jarak pasangan
koordinat, cache jarak eksak, dan tabel meet-in-the-middle berisi keadaan
G1 dalam 8 gerakan dari solved.

Heuristik fase pertama menggabungkan beberapa pattern database yang
admissible: tabel pasangan twist/slice, flip/slice, dan twist/flip, jarak
permutasi sudut, batas turunan jarak G1 sudut, serta dua pattern database
enam sisi terlacak (permutasi + orientasi). Kandidat solusi selalu
disederhanakan dan diverifikasi terhadap kubus asli sebelum diterima.

Penjadwalan berjalan bertahap: pass pertama memberi tiap kubus solusi
valid, tahap rescue memberi anggaran prioritas ke kubus yang belum
terselesaikan, lalu putaran improvement membelanjakan pool node bersama
dengan bobot fokus berdasarkan celah ke batas bawah dan riwayat
kemajuan, dan deep-dive menghabiskan sisa pool dalam slice besar ke
varian paling menjanjikan. Semua batas berupa hitungan node, bukan jam,
sehingga hasil deterministik antar-run.

## Konfigurasi beku

Konfigurasi tertanam di `main.ts` tanpa override lingkungan: slice pass
pertama 60000 node dengan cap 240000 per varian, cap rescue 2000000
(slice 200000), pool improvement 17000000 node dengan slice dasar 300000,
cap per kubus `floor(pool/10*1.4)`, cadangan deep-dive 35% pool (slice
800000), dan share minimum 20000 per varian. Jalur fallback memakai
pass pertama 90000, pool 6000000, slice 400000, cap 1500000.

## Inti WebAssembly

`solver.c` adalah inti C freestanding yang dikompilasi ke WebAssembly
dan tertanam di `main.ts` sebagai base64 dari hasil gzip-9. Perintah
build persisnya:

```sh
clang --target=wasm32 -O3 -nostdlib -Wl,--no-entry -Wl,--export-memory -o solver.wasm solver.c
gzip -9 -c solver.wasm | base64 -w0
```

Modul mengekspor memori linear beserta fungsi sesi (`tpBegin`,
`tpUpdateBest`, `tpStep`), `init`, `cubeLB`, `solveTP`, `mitmSize`,
`getIn`, `getOut`, dan `getCounters`. Tabel pencarian dibangun saat
`init` dipanggil.

## Fallback JavaScript

Bila modul WASM gagal dimuat atau melempar error, mesin JavaScript murni
dengan desain dua fase yang sama mengambil alih. Tabel fallback (tabel
gerakan, jarak pasangan, meet-in-the-middle kedalaman 7, cache fase
kedua, dan dua pattern database lima sisi) dibangun malas hanya pada
jalur ini agar jalur WASM tidak ikut melambat. Statistik kedua jalur
ditulis ke stderr; berkas solusi ditulis bertahap sehingga keluaran
valid tersedia sejak pass pertama selesai.

## Verifikasi lokal

Entri ini diuji lokal pada 6 Desember 2026 sebelum commit. Set practice
menghasilkan skor 700906 dengan 10 dari 10 kubus terselesaikan dalam
191 gerakan total (per kubus 19, 20, 20, 19, 19, 19, 20, 19, 20, 16)
dan 17627591 node terhitung (fase pertama 17078776, fase kedua 548815).
Pengulangan run yang sama memberi berkas solusi yang identik byte demi
byte, sesuai sifat deterministik anggaran berbasis node. Sepuluh set
acak segar (seed 2026120601 sampai 2026120610, masing-masing 10 kubus)
semuanya terselesaikan penuh; skor per set berkisar 685973 sampai
815861, waktu user terburuk 16198 ms, memori puncak terburuk 411 MB,
dan node total per set di bawah 17,8 juta. Uji pass pertama saja
(pool improvement dan rescue dimatikan) menyelesaikan 100 dari 100
kubus acak. Jalur fallback JavaScript, dipaksa aktif dengan merusak
awal string WASM tertanam, menyelesaikan set practice dengan skor
692437 dalam 193 gerakan. Kubus yang sudah tersusun dan kubus invalid
dengan pusat salah sama-sama menghasilkan berkas solusi satu byte
berisi newline dengan kode keluar 0. Pemeriksaan kit lokal
(kit level 129) melaporkan 5 pemeriksaan lolos dan 0 gagal.
