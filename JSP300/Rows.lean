import JSP300.Branches
namespace Erdos364
open Nat

-- Generated from pairs.tsv by scripts/rows.py.
def Listed (n : ℕ) : Prop := ∃ a b c d, Search n a b c d ∧ (b,d) ∈ knownKernels

private theorem row (n a b c d : ℕ) (big : 1 < n) (four : 4 ∣ n)
    (ha : 0 < a) (hb : 0 < b) (sb : Squarefree b) (e : n = a^2*b^3)
    (hc : 0 < c) (hd : 0 < d) (sd : Squarefree d) (f : n+1 = c^2*d^3)
    (cap : n*b^3 ≤ 2^114) (hk : (b,d) ∈ knownKernels) : Listed n :=
  ⟨a,b,c,d,⟨big,four,⟨ha,hb,sb,e⟩,⟨hc,hd,sd,f⟩,cap⟩,hk⟩

private theorem row0 : Listed 8 := by
  apply row 8 1 2 3 1 <;> decide +kernel
private theorem row1 : Listed 288 := by
  apply row 288 6 2 17 1 <;> decide +kernel
private theorem row2 : Listed 9800 := by
  apply row 9800 35 2 99 1 <;> decide +kernel
private theorem row3 : Listed 235224 := by
  apply row 235224 33 6 485 1 <;> decide +kernel
private theorem row4 : Listed 332928 := by
  apply row 332928 204 2 577 1 <;> decide +kernel
private theorem row5 : Listed 465124 := by
  apply row 465124 682 1 61 5 <;> decide +kernel
private theorem row6 : Listed 1825200 := by
  apply row 1825200 260 3 1351 1 <;> decide +kernel
private theorem row7 : Listed 11309768 := by
  apply row 11309768 1189 2 3363 1 <;> decide +kernel
private theorem row8 : Listed 384199200 := by
  apply row 384199200 6930 2 19601 1 <;> decide +kernel
private theorem row9 : Listed 592192224 := by
  apply row 592192224 78 46 24335 1 <;> decide +kernel
private theorem row10 : Listed 13051463048 := by
  apply row 13051463048 40391 2 114243 1 <;> decide +kernel
private theorem row11 : Listed 221322261600 := by
  apply row 221322261600 32010 6 470449 1 <;> decide +kernel
private theorem row12 : Listed 443365544448 := by
  apply row 443365544448 235416 2 665857 1 <;> decide +kernel
private theorem row13 : Listed 865363202000 := by
  apply row 865363202000 83204 5 930249 1 <;> decide +kernel
private theorem row14 : Listed 8192480787000 := by
  apply row 8192480787000 321 430 2862251 1 <;> decide +kernel
private theorem row15 : Listed 13325427460800 := by
  apply row 13325427460800 702520 3 3650401 1 <;> decide +kernel
private theorem row16 : Listed 15061377048200 := by
  apply row 15061377048200 1372105 2 3880899 1 <;> decide +kernel
private theorem row17 : Listed 511643454094368 := by
  apply row 511643454094368 7997214 2 22619537 1 <;> decide +kernel
private theorem row18 : Listed 1558709801289000 := by
  apply row 1558709801289000 1248483 10 39480499 1 <;> decide +kernel
private theorem row19 : Listed 17380816062160328 := by
  apply row 17380816062160328 46611179 2 131836323 1 <;> decide +kernel
private theorem row20 : Listed 208241673295152024 := by
  apply row 208241673295152024 31049667 6 456335045 1 <;> decide +kernel
private theorem row21 : Listed 590436102659356800 := by
  apply row 590436102659356800 271669860 2 768398401 1 <;> decide +kernel
private theorem row22 : Listed 1402766523033033600 := by
  apply row 1402766523033033600 3796260 46 1184384449 1 <;> decide +kernel
private theorem row23 : Listed 1610006506595061124 := by
  apply row 1610006506595061124 1268860318 1 113490317 5 <;> decide +kernel
private theorem row24 : Listed 20057446674355970888 := by
  apply row 20057446674355970888 1583407981 2 4478554083 1 <;> decide +kernel
private theorem row25 : Listed 97286307456665386800 := by
  apply row 97286307456665386800 1898208780 3 9863382151 1 <;> decide +kernel
private theorem row26 : Listed 117725514040791821024 := by
  apply row 117725514040791821024 207130114 14 10850138895 1 <;> decide +kernel
private theorem row27 : Listed 161461422688535037152 := by
  apply row 161461422688535037152 388918 1022 29527189 57 <;> decide +kernel
private theorem row28 : Listed 681362750825443653408 := by
  apply row 681362750825443653408 9228778026 2 26102926097 1 <;> decide +kernel
private theorem row29 : Listed 23146276081390728245000 := by
  apply row 23146276081390728245000 53789260175 2 152139002499 1 <;> decide +kernel
private theorem row30 : Listed 195934173919840627286400 := by
  apply row 195934173919840627286400 30118144980 6 442644523201 1 <;> decide +kernel
private theorem row31 : Listed 786292024016459316676608 := by
  apply row 786292024016459316676608 313506783024 2 886731088897 1 <;> decide +kernel
private theorem row32 : Listed 2995413885506232668808000 := by
  apply row 2995413885506232668808000 154800875592 5 1730726404001 1 <;> decide +kernel
private theorem row33 : Listed 26710782540478226038759688 := by
  apply row 26710782540478226038759688 1827251437969 2 5168247530883 1 <;> decide +kernel
private theorem row34 : Listed 710268068052224243856403200 := by
  apply row 710268068052224243856403200 5128959421040 3 26650854921601 1 <;> decide +kernel
private theorem row35 : Listed 907380314352243226001152800 := by
  apply row 907380314352243226001152800 10650001844790 2 30122754096401 1 <;> decide +kernel
private theorem row36 : Listed 3322829710916250618861165024 := by
  apply row 3322829710916250618861165024 184763974122 46 57643991108495 1 <;> decide +kernel
private theorem row37 : Listed 9482766332091483269809558224 := by
  apply row 9482766332091483269809558224 1011902298628 21 97379496466615 1 <;> decide +kernel
private theorem row38 : Listed 30824219905435791458000435528 := by
  apply row 30824219905435791458000435528 62072759630771 2 175568277047523 1 <;> decide +kernel
private theorem row39 : Listed 184354072372621964859224505624 := by
  apply row 184354072372621964859224505624 29214569580933 6 429364731169925 1 <;> decide +kernel
private theorem row40 : Listed 1047116096470464666346013655168 := by
  apply row 1047116096470464666346013655168 361786555939836 2 1023286908188737 1 <;> decide +kernel
private theorem row41 : Listed 2130548494946799848717665989136 := by
  apply row 2130548494946799848717665989136 1459639851109444 1 20824391977457 17 <;> decide +kernel
private theorem row42 : Listed 5572961543154964861345352253124 := by
  apply row 5572961543154964861345352253124 2360712083917682 1 211148507797805 5 <;> decide +kernel
private theorem row43 : Listed 9718304978537581699085289156000 := by
  apply row 9718304978537581699085289156000 98581463666034 10 3117419602578001 1 <;> decide +kernel
private theorem row44 : Listed 35571123060090362864306463840200 := by
  apply row 35571123060090362864306463840200 2108646576008245 2 5964153172084899 1 <;> decide +kernel
private theorem row45 : Listed 1208371067946601872720073756911648 := by
  apply row 1208371067946601872720073756911648 12290092900109634 2 34761632124320657 1 <;> decide +kernel

theorem mem_iff_listed (n : ℕ) : n ∈ candidateCenters ↔ Listed n := by
  constructor
  · intro hn
    simp only [candidateCenters, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
    · exact row32
    · exact row33
    · exact row34
    · exact row35
    · exact row36
    · exact row37
    · exact row38
    · exact row39
    · exact row40
    · exact row41
    · exact row42
    · exact row43
    · exact row44
    · exact row45
  · rintro ⟨a,b,c,d,h,hk⟩
    exact known_complete h hk
end Erdos364
