import BinaryUpperFixedObstruction

/-! Excluding four supplier incidences above the first ordinary-prime window
by the order of the corresponding base and a forced divisor that is 2 mod 3. -/
namespace FermatUpperSourcePhases8039
open FermatFixed8039Phase (y)
open FermatK4MultiplierWindow FermatOddSources FermatK4LucasTable
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (excluded_residue)

private theorem divides_shift {q x d v:ℕ} (run:power q x d=(d,v)) (finish:(v:ZMod q)+1=0) : q∣x^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,F64ThirtyOne.eval_power run]
  exact finish

set_option maxRecDepth 8192 in
theorem exclude_147578456180713193473_65537 {n m:ℕ} (h:Branch n y m) : ¬147578456180713193473∣shift n 65537 := by
  intro hit
  let e:=n.factorization 65537
  have r : 147578456180713193473∣65537^e+1 := by simpa only [shift,add_comm (1:ℕ),e] using hit
  have dy:=FermatFixed8039SourceRows.half_order (j:=14) (h:=375311422171817) (by decide) (by decide) (by decide +kernel) r
  change 32768∣e+16384 at dy
  have op47:=FermatUpperSource8039.odd_order (s:=47) (b:=261663929398427648) (v:=19351731100679773482) (by norm_num1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r
  have op65537:=FermatUpperSource8039.odd_order (s:=65537) (b:=187652847730688) (v:=15060651884294907814) (by norm_num1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r
  have od : 3080239∣e := (by decide : Nat.Coprime 47 65537).mul_dvd_of_dvd_of_dvd op47 op65537
  have shifted : 32768∣e+50466635776 := by
    rw [show e+50466635776=(e+16384)+50466619392 by omega]
    exact dvd_add dy (by decide)
  have joined : 100933271552∣e+50466635776 := (by decide : Nat.Coprime 3080239 32768).mul_dvd_of_dvd_of_dvd (dvd_add od (by decide)) shifted
  have phase : e%(2*50466635776)=50466635776 := by clear * - joined; omega
  have rep:=(h.repeats 65537).mp (by simp)
  have src : 65537∣n := (dvd_pow_self _ (by decide : 2≠0)).trans rep.2.2
  apply excluded_residue (q:=807466172417) (d:=50466635776) h.perfect rep.1 src (by decide) _ (FermatFixed8039Phase.minor h (by decide) (by decide)) phase
  exact divides_shift (v:=807466172416) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem exclude_4120281214752252887041_1543489 {n m:ℕ} (h:Branch n y m) : ¬4120281214752252887041∣shift n y := by
  intro hit
  let e:=n.factorization y
  have r : 4120281214752252887041∣y^e+1 := by simpa only [shift,add_comm (1:ℕ),e] using hit
  have dy:=FermatFixed8039SourceRows.half_order (j:=16) (h:=952583362637665) (by decide) (by decide) (by decide +kernel) r
  change 131072∣e+65536 at dy
  have op11:=FermatUpperSource8039.odd_order (s:=11) (b:=11350636955240366080) (v:=1259248255001120691429) (by norm_num1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r
  have od := op11
  have shifted : 131072∣e+720896 := by
    rw [show e+720896=(e+65536)+655360 by omega]
    exact dvd_add dy (by decide)
  have joined : 1441792∣e+720896 := (by decide : Nat.Coprime 11 131072).mul_dvd_of_dvd_of_dvd (dvd_add od (by decide)) shifted
  have phase : e%(2*720896)=720896 := by clear * - joined; omega
  have rep:=(h.repeats y).mp (by simp)
  have src : y∣n := (dvd_pow_self _ (by decide : 2≠0)).trans rep.2.2
  apply excluded_residue (q:=40370177) (d:=720896) h.perfect rep.1 src (by decide) _ (FermatFixed8039Phase.minor h (by decide) (by decide)) phase
  exact divides_shift (v:=40370176) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem exclude_4876602231746510979073_1543489 {n m:ℕ} (h:Branch n y m) : ¬4876602231746510979073∣shift n y := by
  intro hit
  let e:=n.factorization y
  have r : 4876602231746510979073∣y^e+1 := by simpa only [shift,add_comm (1:ℕ),e] using hit
  have dy:=FermatFixed8039SourceRows.half_order (j:=19) (h:=4650690299746047) (by decide) (by decide) (by decide +kernel) r
  change 1048576∣e+524288 at dy
  have op101:=FermatUpperSource8039.odd_order (s:=101) (b:=48283190413331791872) (v:=2248365189002944536104) (by norm_num1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r
  have od := op101
  have shifted : 1048576∣e+52953088 := by
    rw [show e+52953088=(e+524288)+52428800 by omega]
    exact dvd_add dy (by decide)
  have joined : 105906176∣e+52953088 := (by decide : Nat.Coprime 101 1048576).mul_dvd_of_dvd_of_dvd (dvd_add od (by decide)) shifted
  have phase : e%(2*52953088)=52953088 := by clear * - joined; omega
  have rep:=(h.repeats y).mp (by simp)
  have src : y∣n := (dvd_pow_self _ (by decide : 2≠0)).trans rep.2.2
  apply excluded_residue (q:=97751400449) (d:=52953088) h.perfect rep.1 src (by decide) _ (FermatFixed8039Phase.minor h (by decide) (by decide)) phase
  exact divides_shift (v:=97751400448) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem exclude_4876602231746510979073_65537 {n m:ℕ} (h:Branch n y m) : ¬4876602231746510979073∣shift n 65537 := by
  intro hit
  let e:=n.factorization 65537
  have r : 4876602231746510979073∣65537^e+1 := by simpa only [shift,add_comm (1:ℕ),e] using hit
  have dy:=FermatFixed8039SourceRows.half_order (j:=14) (h:=4650690299746047) (by decide) (by decide) (by decide +kernel) r
  change 32768∣e+16384 at dy
  have op101:=FermatUpperSource8039.odd_order (s:=101) (b:=1508849700416618496) (v:=2766099113142884554851) (by norm_num1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r
  have od := op101
  have shifted : 32768∣e+1654784 := by
    rw [show e+1654784=(e+16384)+1638400 by omega]
    exact dvd_add dy (by decide)
  have joined : 3309568∣e+1654784 := (by decide : Nat.Coprime 101 32768).mul_dvd_of_dvd_of_dvd (dvd_add od (by decide)) shifted
  have phase : e%(2*1654784)=1654784 := by clear * - joined; omega
  have rep:=(h.repeats 65537).mp (by simp)
  have src : 65537∣n := (dvd_pow_self _ (by decide : 2≠0)).trans rep.2.2
  apply excluded_residue (q:=1145110529) (d:=1654784) h.perfect rep.1 src (by decide) _ (FermatFixed8039Phase.minor h (by decide) (by decide)) phase
  exact divides_shift (v:=1145110528) (by decide +kernel) (by decide +kernel)
end FermatUpperSourcePhases8039
