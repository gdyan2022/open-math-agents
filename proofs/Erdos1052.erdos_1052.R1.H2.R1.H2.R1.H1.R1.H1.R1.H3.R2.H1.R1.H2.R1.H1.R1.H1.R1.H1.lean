import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Every prime factor of the binary component in the four-repeated-prime F6 branch
is at least 46337. The multiplicative order of -2^64 modulo a prime factor divides the
odd index, and 256 times that order divides p-1. The remaining finite check uses at
most 180 modular tests. At index 31 a Lucas certificate and the excluded divisor 11
force a fifth repeated prime. The source comments credit the earlier cofactor and
binary-order arguments. -/

namespace F64SupportSieveProof
/- Binary suppliers in the F6/991/1783 branch. At binary valuation a=64 mod 128,
each of 5, 11, 17, 19, 43, 59, 67, 103, 127, 157, 167 dividing a forces two
additional distinct repeated odd primes exceeding 30000. The thickness hypothesis then
forces at least five repeated primes, even for one such divisor. Contributions
from different listed divisors are disjoint. The nine small witnesses were found
by a bounded order sieve. For 11 and 19 the witnesses come from the Cunningham
Project main table for 2^704+1 and 2^1216+1, November 2026:
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt.
The checked identities only use divisibility and coprimality. Earlier work by
@cmillehan probed 13 via 3329 and strengthened the 23 branch. @mfmiami employed
mod-three cofactors and the supplier chains. We use their underlying method and
the parent reductions' direct order bound. -/

namespace F64CofactorBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)

def table : List (ℕ × ℕ) :=
  [(5,286721),(11,60299259845689822028046342401),(17,544001),(19,36713210266033084673),(43,176129),(59,75521),(67,583169),
   (103,184577),(127,422657),(157,40193),(167,1496321)]

def mask : ℕ := ∏ k ∈ range 235, (128*k+1)
def fixed : ℕ := 2*5*137089*67280421310721
def cofactor (d b : ℕ) := (2^(64*d)+1)/((2^64+1)*b)

private def checks (d b : ℕ) : Prop :=
  let c := cofactor d b
  Nat.Coprime 64 d ∧ b % 3 = 2 ∧ c % 3 = 2 ∧
    (2^64+1)*(b*c) = 2^(64*d)+1 ∧ Nat.Coprime b c ∧
    Nat.Coprime (b*c) fixed ∧ Nat.Coprime (b*c) mask

private instance (d b : ℕ) : Decidable (checks d b) := by unfold checks; infer_instance

set_option maxRecDepth 4000 in
private theorem verified : table.all (fun a => decide (checks a.1 a.2)) = true := by decide +kernel

private theorem extend {a d : ℕ} (ha : a%128=64) (cop : Nat.Coprime 64 d) (dv : d ∣ a) :
    2^(64*d)+1 ∣ 2^a+1 := by
  have h64 : 64∣a := by omega
  obtain ⟨s,hs⟩ := cop.mul_dvd_of_dvd_of_dvd h64 dv
  have odd : Odd s := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨t,ht⟩
    have big : 128∣a := ⟨d*t,by rw [hs,ht]; ring⟩
    omega
  have h := odd.nat_add_dvd_pow_add_pow (2^(64*d)) 1
  rwa [one_pow,←pow_mul,←hs] at h

private theorem mask_dvd {p : ℕ} (small : p ≤ 30000) (res : 128 ∣ p-1) (pos : 0<p) : p ∣ mask := by
  let k := (p-1)/128
  have exactK : 128*k+1=p := by dsimp [k]; omega
  have low : k ∈ range 235 := by rw [mem_range]; dsimp [k]; omega
  exact exactK ▸ (dvd_prod_of_mem (fun i : ℕ => 128*i+1) low)

private theorem large_of_cut {p a v : ℕ} (pp : p.Prime) (pv : p∣v) (maskCop : Nat.Coprime v mask)
    (fixedCop : Nat.Coprime v fixed) (base : v∣2^a+1) (ha : a%128=64) :
    30000 < p ∧ p ≠ 67280421310721 ∧ p ≠ 137089 := by
  have noF : ¬p∣fixed := fun dv => (pp.not_dvd_one (fixedCop ▸ Nat.dvd_gcd pv dv))
  have not2 : p ≠ 2 := fun e => noF (e ▸ (by decide : 2∣fixed))
  have gt : 2<p := by have := pp.two_le; omega
  have r := direct_order_dvd (k:=6) pp gt (show 2^6∣a by norm_num; omega) (pv.trans base)
  norm_num at r
  have big : 30000 < p := by
    by_contra! small
    exact pp.not_dvd_one (maskCop ▸ Nat.dvd_gcd pv (mask_dvd small r pp.pos))
  exact ⟨big,fun e => noF (e ▸ (by decide : 67280421310721 ∣ fixed)),
    fun e => noF (e ▸ (by decide : 137089 ∣ fixed))⟩

private theorem thin_four {p q : ℕ} {S : Finset ℕ}
    (hp : p∈S) (hq : q∈S) (big : 67280421310721∈S) (mid : 137089∈S) (ncard : S.card≤4)
    (pbig : 30000<p) (qbig : 30000<q) (ne : p≠q)
    (pq1 : p≠67280421310721) (pq2 : p≠137089)
    (qq1 : q≠67280421310721) (qq2 : q≠137089) :
    ∏ z∈S,(1+5/(z:ℚ)) ≤ 2501/2500 := by
  let T : Finset ℕ := {p,q,67280421310721,137089}
  have sub : T ⊆ S := by simpa [T,insert_subset_iff] using And.intro hp ⟨hq,big,mid⟩
  have card : T.card=4 := by simp [T,Finset.card_insert_of_notMem,ne,pq1,pq2,qq1,qq2]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega : S.card≤T.card)
  rw [←eq]
  simp [T, ne,pq1,pq2,qq1,qq2]
  calc
    _ ≤ (1+5/(30000:ℚ))*((1+5/(30000:ℚ))*((1+5/(67280421310721:ℚ))*(1+5/(137089:ℚ)))) := by
      gcongr
      · exact_mod_cast pbig.le
      · exact_mod_cast qbig.le
    _ ≤ _ := by norm_num

/-- Every listed odd divisor of the binary exponent forces at least five repeated primes. -/
theorem large_support {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p) (five : 5∣n)
    (ha : padicValNat 2 n % 128 = 64) (bm : 67280421310721∈S) (mm : 137089∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) {d b : ℕ} (choice : (d,b)∈table)
    (dv : d∣padicValNat 2 n) : 5≤S.card := by
  let a := padicValNat 2 n
  change a%128=64 at ha
  have two : 2∣n := dvd_of_one_le_padicValNat (show 1≤a by omega)
  obtain ⟨K,K',P,hP,hK,_,_,bal,mem⟩ := setup7 hn hS two
  obtain ⟨_,S5,S2,_,_,_,_,_⟩ := facts hP hK bal
  have small (p : ℕ) (lt : p<128) : p∉S := fun h => (Nat.not_le.mpr lt) (dom p h)
  have m5 := (mem 5).mpr ⟨by norm_num,by decide,five,small _ (by decide)⟩
  have forced (p : ℕ) (pp:p.Prime) (lb:30000<p) (div:p∣2^a+1) (res:p%3=2) : p∈S := by
    by_contra out
    have same := S2 3 (by norm_num) (by decide) (small _ (by decide)) p (S5 p pp (by omega) out div)
      5 m5 (by omega) (by decide)
    omega
  obtain ⟨cp,br,cr,de,bc,fx,mk⟩ := of_decide_eq_true (List.all_eq_true.mp verified (d,b) choice)
  let c := cofactor d b
  have divides : b*c ∣ 2^(64*d)+1 := by
    rw [←de]
    exact dvd_mul_left _ _
  have pc : b*c ∣ 2^a+1 := divides.trans (extend ha cp dv)
  obtain ⟨p,pp,pb,pr⟩ := exists_prime_mod3 b br
  obtain ⟨q,qp,qc,qr⟩ := exists_prime_mod3 c cr
  have bothp := pb.trans (dvd_mul_right b c)
  have bothq := qc.trans (dvd_mul_left c b)
  obtain ⟨pbig,pq1,pq2⟩ := large_of_cut pp bothp mk fx pc ha
  obtain ⟨qbig,qq1,qq2⟩ := large_of_cut qp bothq mk fx pc ha
  have ne : p≠q := by
    rintro rfl
    exact pp.not_dvd_one (bc ▸ Nat.dvd_gcd pb qc)
  have ps := forced p pp pbig (bothp.trans pc) pr
  have qs := forced q qp qbig (bothq.trans pc) qr
  by_contra! short
  exact (not_le_of_gt thick) (thin_four ps qs bm mm (by omega) pbig qbig ne pq1 pq2 qq1 qq2)



end F64CofactorBudget

/- The two-prime argument for the odd multiplier 31 in the F6/991/1783
branch is sharpened by a third forced prime. The 35-digit factor M is
1 modulo 3, but 11 divides M+1. Its primality is certified by a nine-node
Lucas tree. The bitwise modular verification is adapted from @intellicoins1
(5f5f1871cf). The smaller explicit factor and mod-three cofactor at 31
are used in earlier work by @mfmiami and in #70137. -/

namespace F64ThirtyOne
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

lemma square_trace (a m : ℕ) (xs : List Bool) (u v : ℕ)
    (init : (a:ZMod m)^u=(v:ZMod m)) :
    let z := xs.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (u,v)
    (a:ZMod m)^z.1=(z.2:ZMod m) := by
  induction xs generalizing u v with
  | nil => exact init
  | cons b xs ih =>
    apply ih
    cases b <;> simp [pow_add,pow_mul,pow_two,init]

lemma eval_power {a m e v : ℕ}
    (cert : e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (0,1) = (e,v)) :
    (a:ZMod m)^e=(v:ZMod m) := by
  have h := square_trace a m e.bits.reverse 0 1 (by simp)
  simpa only [cert] using h


lemma prime_certificate (n a : ℕ) (L : List (ℕ×ℕ×ℕ))
    (prod : (L.map (fun c => c.1^c.2.1)).prod=n-1)
    (ps : ∀ c∈L,c.1.Prime) :
    let run := fun e : ℕ => e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat,(z.2*z.2*(if b then a else 1))%n)) (0,1)
    run (n-1)=(n-1,1) → (∀ c∈L, run ((n-1)/c.1)=((n-1)/c.1,c.2.2) ∧
      c.2.2%n≠1%n) → n.Prime := by
  dsimp only
  intro full every
  apply lucas_primality n (a:ZMod n) (by simpa only [Nat.cast_one] using eval_power full)
  intro q hq hd
  rw [←prod] at hd
  obtain ⟨y,hy,hdy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hy
  subst y
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ps c hc)).mp (hq.dvd_of_dvd_pow hdy)
  subst q
  obtain ⟨trace,diff⟩ := every c hc
  rw [eval_power trace]
  intro eq
  apply diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
private theorem cert_106627 : Nat.Prime 106627 := by
  apply prime_certificate 106627 2 [(2,1,106626),(3,1,77495),(13,1,75270),(1367,1,92654)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem cert_229213 : Nat.Prime 229213 := by
  apply prime_certificate 229213 2 [(2,2,229212),(3,2,155915),(6367,1,44058)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1

private theorem cert_6441307 : Nat.Prime 6441307 := by
  apply prime_certificate 6441307 2 [(2,1,6441306),(3,1,2867070),(29,1,5285991),(37019,1,3504566)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem cert_9383177 : Nat.Prime 9383177 := by
  apply prime_certificate 9383177 5 [(2,3,9383176),(11,1,2314858),(106627,1,6460452)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact cert_106627

private theorem cert_44008897 : Nat.Prime 44008897 := by
  apply prime_certificate 44008897 15 [(2,6,44008896),(3,1,16266108),(229213,1,705985)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact cert_229213

private theorem cert_2533457791 : Nat.Prime 2533457791 := by
  apply prime_certificate 2533457791 3 [(2,1,2533457790),(3,3,2460700648),(5,1,1907847449),(9383177,1,1885648984)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact cert_9383177

private theorem cert_10346106141738378659 : Nat.Prime 10346106141738378659 := by
  apply prime_certificate 10346106141738378659 2 [(2,1,10346106141738378658),(317,1,7272160976479409069),(6441307,1,4196615894750545102),(2533457791,1,9908273551135576809)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact cert_6441307
  · exact cert_2533457791

private theorem cert_20692212283476757319 : Nat.Prime 20692212283476757319 := by
  apply prime_certificate 20692212283476757319 7 [(2,1,20692212283476757318),(10346106141738378659,1,49)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl
  · norm_num1
  · exact cert_10346106141738378659

private theorem cert_12336233736216589035035405211169537 : Nat.Prime 12336233736216589035035405211169537 := by
  apply prime_certificate 12336233736216589035035405211169537 5 [(2,8,12336233736216589035035405211169536),(3,1,9147127367104641653748682281135561),(31,1,2359907472258380923908240572449535),(569,1,9984807731916934179358953285073557),(44008897,1,6315480413505964974792959452950245),(20692212283476757319,1,4222327565279812770162103554376839)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact cert_44008897
  · exact cert_20692212283476757319

private theorem extend {a d : ℕ} (ha : a%128=64) (cop : Nat.Coprime 64 d) (dv : d ∣ a) :
    2^(64*d)+1 ∣ 2^a+1 := by
  have h64 : 64∣a := by omega
  obtain ⟨s,hs⟩ := cop.mul_dvd_of_dvd_of_dvd h64 dv
  have odd : Odd s := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨t,ht⟩
    have big : 128∣a := ⟨d*t,by rw [hs,ht]; ring⟩
    omega
  have h := odd.nat_add_dvd_pow_add_pow (2^(64*d)) 1
  rwa [one_pow,←pow_mul,←hs] at h


abbrev M : ℕ := 12336233736216589035035405211169537
private def comp : ℕ := (2^1984+1)/((2^64+1)*7937*M)

theorem catalyst : M.Prime := cert_12336233736216589035035405211169537

set_option maxRecDepth 4000 in
/-- With at most four repeated odd primes, 31 cannot divide the binary exponent. -/
theorem fifth {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p) (five : 5∣n)
    (no11 : ¬11∣n) (ha : padicValNat 2 n%128=64)
    (bm : 67280421310721∈S) (mm : 137089∈S) (dv : 31∣padicValNat 2 n) :
    5≤S.card ∧ M∈S ∧ 7937∈S := by
  let a:=padicValNat 2 n
  change a%128=64 at ha
  have two : 2∣n := dvd_of_one_le_padicValNat (show 1≤a by omega)
  obtain ⟨K,K',P,hP,hK,_,_,bal,mem⟩ := setup7 hn hS two
  obtain ⟨S1,S5,S2,_,_,_,_,_⟩ := facts hP hK bal
  have small (p : ℕ) (lt : p<128) : p∉S := fun h => (Nat.not_le.mpr lt) (dom p h)
  have m5 := (mem 5).mpr ⟨by norm_num,by decide,five,small _ (by decide)⟩
  have forced (p : ℕ) (pp:p.Prime) (p2:p≠2) (p5:p≠5) (div:p∣2^a+1) (res:p%3=2) : p∈S := by
    by_contra out
    exact p5 (S2 3 (by norm_num) (by decide) (small _ (by decide)) p (S5 p pp p2 out div)
      5 m5 (by omega) (by decide))
  have full := extend ha (by decide : Nat.Coprime 64 31) dv
  rw [show (64:ℕ)*31=1984 by decide] at full
  have mPart := (show M∣2^1984+1 by decide +kernel).trans full
  have rPart := (show 7937∣2^1984+1 by decide +kernel).trans full
  have cPart := (show comp∣2^1984+1 by decide +kernel).trans full
  have rmem := forced 7937 (by norm_num1) (by decide) (by decide) rPart (by decide)
  have mmem : M∈S := by
    by_contra absent
    have ordinary := S5 M catalyst (by decide) absent mPart
    have supply := S1 11 (by norm_num) (by decide) (small _ (by decide)) M ordinary (by decide)
    exact no11 ((mem 11).mp supply).2.2.1
  obtain ⟨q,qp,qc,qr⟩ := exists_prime_mod3 comp (by decide +kernel)
  have neq (z : ℕ) (no : ¬z∣comp) : q≠z := fun e => no (e ▸ qc)
  have qm := forced q qp (neq 2 (by decide +kernel)) (neq 5 (by decide +kernel)) (qc.trans cPart) qr
  have qr' := neq 7937 (by decide +kernel)
  have qM := neq M (by decide +kernel)
  have qB := neq 67280421310721 (by decide +kernel)
  have qm' := neq 137089 (by decide +kernel)
  let U : Finset ℕ := {q,7937,M,67280421310721,137089}
  have sub : U ⊆ S := by simpa [U,insert_subset_iff] using And.intro qm ⟨rmem,mmem,bm,mm⟩
  have card : U.card=5 := by simp [U, Finset.card_insert_of_notMem, qr',qM,qB,qm',M]
  exact ⟨card ▸ card_le_card sub,mmem,rmem⟩

end F64ThirtyOne

/- The quadratic character of 2 doubles the basic period bound for a
prime divisor of 2^(64*m)+1. No primality hypothesis is imposed on the odd
order e of -2^64. The initial 128 divisibility uses the parent reduction's
direct_order_dvd. -/

namespace F64Order256
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)

theorem period {p m : ℕ} (pp : p.Prime) (om : Odd m) (seed : p∣2^(64*m)+1) :
    let e := orderOf (-((2:ZMod p)^64))
    e∣m ∧ 256*e∣p-1 := by
  intro e
  have ge := pp.two_le
  have tw : 2∣2^(64*m) := dvd_pow_self 2 (by have := om.pos; omega)
  have gt : 2 < p := by
    by_contra! tiny
    have z : p=2 := by omega
    rw [z] at seed
    omega
  have h128 := direct_order_dvd (k:=6) pp gt (show 2^6∣64*m from dvd_mul_right _ _) seed
  norm_num at h128
  let _ : Fact p.Prime := ⟨pp⟩
  have neg : (-1:ZMod p) ≠ 1 := by
    intro h
    have zero : (2:ZMod p)=0 := by linear_combination -h
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact (Nat.not_le.mpr gt) (Nat.le_of_dvd (by decide) dv)
  have hseed := (ZMod.natCast_eq_zero_iff (2^(64*m)+1) p).mpr seed
  push_cast at hseed
  have binary : (2:ZMod p)^(64*m) = -1 := eq_neg_of_add_eq_zero_left hseed
  have root : (-((2:ZMod p)^64))^m=1 := by rw [om.neg_pow,←pow_mul,binary,neg_neg]
  have oddOrder : e∣m := orderOf_dvd_of_pow_eq_one root
  have odd := om.of_dvd_nat oddOrder
  have unit : -((2:ZMod p)^64)≠0 := by
    intro zero
    rw [zero,zero_pow om.pos.ne'] at root
    exact zero_ne_one root
  have ed : e∣p-1 := ZMod.orderOf_dvd_card_sub_one unit
  obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mpr (Or.inl (by omega))
  rw [←pow_two] at hy
  have stage : (y^m)^(2^7) = -1 :=
    calc
      _ = (y^2)^(64*m) := by rw [←pow_mul,←pow_mul]; congr 1; ring
      _ = _ := by rw [←hy]; exact binary
  have main : orderOf (y^m)=2^(7+1) := orderOf_eq_prime_pow (p:=2) (n:=7)
    (by rw [stage]; exact neg) (by rw [pow_succ,pow_mul,stage]; norm_num)
  have yu : y^m≠0 := by
    intro zero
    rw [zero,zero_pow (by decide)] at stage
    exact one_ne_zero (neg_eq_zero.mp stage.symm)
  have d256 := ZMod.orderOf_dvd_card_sub_one yu
  rw [main] at d256
  change 256∣p-1 at d256
  have cop : Nat.Coprime 256 e := odd.coprime_two_left.pow_left 8
  exact ⟨oddOrder,cop.mul_dvd_of_dvd_of_dvd d256 ed⟩

end F64Order256

/- For odd index m coprime to 3,5,13,23,31,157, every prime factor of 2^(64m)+1
is at least 46337. This includes primes in either nonzero residue class modulo 3. -/

namespace F64DirectFloor
open Finset

def bad := 2*3*5*13*23*31*157
private def period (k : ℕ) := k / k.gcd (bad^9)

private theorem rows : (List.range 180).all (fun j =>
    let k := j+1
    decide (Odd (period k) ∧ k∣period k * bad^9 ∧
      ¬(256*k+1)∣(2^64)^(period k)+1)) = true := by decide +kernel

theorem clean {a m : ℕ} (om : Odd m) (shape : a=64*m) (no3 : ¬3∣a)
    (no5 : ¬5∣a) (no13 : ¬13∣a) (no23 : ¬23∣a) (no31 : ¬31∣a)
    (no157 : ¬157∣a) : m.Coprime bad := by
  have cop {d : ℕ} (dp : d.Prime) (nd : ¬d∣a) : m.Coprime d :=
    (dp.coprime_iff_not_dvd.mpr (fun dv => nd (shape ▸ dv.trans (dvd_mul_left _ _)))).symm
  unfold bad
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨⟨⟨Nat.coprime_two_right.mpr om,cop (by decide) no3⟩,cop (by decide) no5⟩,
    cop (by decide) no13⟩,cop (by decide) no23⟩,cop (by decide) no31⟩,cop (by decide) no157⟩

theorem floor {m p : ℕ} (om : Odd m) (cop : m.Coprime bad)
    (pp : p.Prime) (seed : p∣2^(64*m)+1) : 46337≤p := by
  let x := -((2:ZMod p)^64)
  let e := orderOf x
  obtain ⟨em,full⟩ := F64Order256.period pp om seed
  change e∣m at em
  change 256*e∣p-1 at full
  have d256 : 256∣p-1 := (dvd_mul_right 256 e).trans full
  obtain ⟨k,hk⟩ := d256
  have ep : p=256*k+1 := by have := pp.two_le; omega
  have ek : e∣k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<256) (hk ▸ full)
  by_contra! low
  have kr : k-1<180 := by omega
  have pos : k-1+1=k := by have := pp.two_le; omega
  have row := of_decide_eq_true (List.all_eq_true.mp rows (k-1) (List.mem_range.mpr kr))
  rw [pos,←ep] at row
  obtain ⟨od,dv,exc⟩ := row
  have cp := (cop.pow_right 9).of_dvd_left em
  have ⟨j,hj⟩ : e∣period k := cp.dvd_of_dvd_mul_right (ek.trans dv)
  have z : x^(period k)=1 := by rw [hj,pow_mul,pow_orderOf_eq_one,one_pow]
  change (-((2:ZMod p)^64))^(period k)=1 at z
  rw [od.neg_pow] at z
  apply exc
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  linear_combination -z

theorem mid_never {m : ℕ} (om : Odd m) : ¬137089∣2^(64*m)+1 := by
  intro dv
  obtain ⟨_,d⟩ := F64Order256.period (by norm_num1 : Nat.Prime 137089) om dv
  exact (by decide : ¬256∣137089-1) ((dvd_mul_right 256 _).trans d)

end F64DirectFloor
end F64SupportSieveProof

open F64SupportSieveProof in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n a eq hn S hS dom five no11 ha qm mm thick four no3 no13 no23
  subst a
  have no5th : ¬5≤S.card := by omega
  have no31 (dv : 31∣padicValNat 2 n) := no5th (F64ThirtyOne.fifth hn hS dom five no11 ha qm mm dv).1
  have excluded (d b : ℕ) (it : (d,b)∈F64CofactorBudget.table) (dv : d∣padicValNat 2 n) :=
    no5th (F64CofactorBudget.large_support hn hS dom five ha qm mm thick it dv)
  let m := 2*(padicValNat 2 n/128)+1
  have shape : padicValNat 2 n=64*m := by dsimp [m]; omega
  have om : Odd m := ⟨padicValNat 2 n/128,rfl⟩
  have cop := F64DirectFloor.clean om shape no3 (excluded 5 286721 (by decide)) no13 no23 no31
    (excluded 157 40193 (by decide))
  refine ⟨no31,?_,?_⟩
  · rw [shape]
    exact F64DirectFloor.mid_never om
  · intro p pp seed
    rw [shape] at seed
    exact F64DirectFloor.floor om cop pp seed
