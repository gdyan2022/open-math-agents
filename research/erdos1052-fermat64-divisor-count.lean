import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1
import Mathlib

/-! Binary suppliers in the F6/991/1783 branch. At binary valuation a=64 mod 128,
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


private def mass (i : ℕ × ℕ) := i.2 * cofactor i.1 i.2

private def fresh (i : ℕ × ℕ) := (mass i).primeFactors.filter (fun p => p % 3 = 2)

def active (a : ℕ) := table.toFinset.filter (fun i => i.1 ∣ a)

set_option maxRecDepth 4000 in
private theorem blocks_coprime (i : ℕ × ℕ) (it : i∈table) (j : ℕ × ℕ) (jt : j∈table) (ne : i≠j) :
    Nat.Coprime (mass i) (mass j) := by
  have cert : table.all (fun i => table.all (fun j => decide (i=j ∨ Nat.Coprime (mass i) (mass j)))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert i it) j jt)
  exact h.resolve_left ne

theorem joint_budget {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p) (five : 5∣n)
    (ha : padicValNat 2 n % 128 = 64) (bm : 67280421310721∈S) (mm : 137089∈S) :
    2 + 2*(active (padicValNat 2 n)).card ≤ S.card := by
  classical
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
  let I := active a
  let U := I.biUnion fresh
  let F : Finset ℕ := {137089,67280421310721}
  have desk {i : ℕ × ℕ} (hi : i∈I) : i∈table ∧ i.1 ∣ a :=
    ⟨List.mem_toFinset.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have local_bounds (i : ℕ × ℕ) (hi : i∈I) :
      2≤(fresh i).card ∧ ∀p∈fresh i,p∈S ∧ p∉F := by
    obtain ⟨it,dv⟩ := desk hi
    obtain ⟨cp,br,cr,de,bc,fx,mk⟩ := of_decide_eq_true (List.all_eq_true.mp verified i it)
    have divides : mass i ∣ 2^(64*i.1)+1 := by rw [←de]; exact dvd_mul_left _ _
    have power := divides.trans (extend ha cp dv)
    have nz : mass i ≠ 0 := ne_zero_of_dvd_ne_zero (by positivity : 2^a+1 ≠ 0) power
    obtain ⟨p,pp,pb,pr⟩ := exists_prime_mod3 i.2 br
    obtain ⟨q,qp,qc,qr⟩ := exists_prime_mod3 (cofactor i.1 i.2) cr
    have pm : p ∣ mass i := pb.trans (dvd_mul_right _ _)
    have qm : q ∣ mass i := qc.trans (dvd_mul_left _ _)
    have ne : p ≠ q := by
      rintro rfl
      exact pp.not_dvd_one (bc ▸ Nat.dvd_gcd pb qc)
    have ps : p∈fresh i := mem_filter.mpr ⟨pp.mem_primeFactors pm nz,pr⟩
    have qs : q∈fresh i := mem_filter.mpr ⟨qp.mem_primeFactors qm nz,qr⟩
    have sub : ({p,q}:Finset ℕ) ⊆ fresh i := by simpa [insert_subset_iff] using And.intro ps qs
    constructor
    · simpa [ne] using card_le_card sub
    · intro z hz
      obtain ⟨zf,zr⟩ := mem_filter.mp hz
      have zp := Nat.prime_of_mem_primeFactors zf
      have zm := Nat.dvd_of_mem_primeFactors zf
      obtain ⟨lb,zq,zp'⟩ := large_of_cut zp zm mk fx power ha
      exact ⟨forced z zp lb (zm.trans power) zr,by simp [F,zq,zp']⟩
  have separated : (I:Set (ℕ × ℕ)).PairwiseDisjoint fresh := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro p hp hq
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have cmp := blocks_coprime i (desk hi).1 j (desk hj).1 ne
    exact pp.not_dvd_one (cmp ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1))
  have count : 2*I.card ≤ U.card := by
    change 2*I.card ≤ (I.biUnion fresh).card
    rw [card_biUnion separated]
    simpa [Nat.mul_comm] using (sum_le_sum (f:=fun _ => 2) (g:=fun i => (fresh i).card)
      (fun i hi => (local_bounds i hi).1))
  have noF : Disjoint F U := by
    apply disjoint_left.mpr
    intro p pf pu
    obtain ⟨i,hi,ip⟩ := mem_biUnion.mp pu
    exact ((local_bounds i hi).2 p ip).2 pf
  have sub : F ∪ U ⊆ S := by
    apply union_subset
    · simpa [F,insert_subset_iff] using And.intro mm bm
    · intro p hp
      obtain ⟨i,hi,ip⟩ := mem_biUnion.mp hp
      exact ((local_bounds i hi).2 p ip).1
  have total := card_le_card sub
  rw [card_union_of_disjoint noF,show F.card=2 by decide] at total
  exact (Nat.add_le_add_left count 2).trans total

end F64CofactorBudget
#print axioms F64CofactorBudget.large_support
#print axioms F64CofactorBudget.joint_budget
