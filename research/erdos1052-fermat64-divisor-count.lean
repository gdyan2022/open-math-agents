import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1
import Mathlib
import Mathlib.NumberTheory.Multiplicity
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Restrictions on the binary exponent in the four-repeated-prime F6 branch

Let a be the binary valuation and B=2^64. Under the hypotheses of the support-four branch,
take an odd prime d dividing a and coprime to B+1, with d outside {13,23,31}. Among all
such d, at most one pair (d,p) has a prime p congruent to 2 modulo 3 dividing
(B^d+1)/(B+1). Its valuation in that quotient is even, p is greater than 30000,
128d divides p-1, and 2^(p-1) is congruent to 1 modulo p^2.

The finite divisor bounds use the supplier argument of @mfmiami and the order computation
in the upstream F6 reductions. @AlfredMelson (70e8ce076d, NovemberThickFermat.blocks_24640)
used the same pair 286721 and the complementary factor for index 5, and related pairs at
composite indices 55 and 77 in a different branch. @cmillehan studied the index 13 and
strengthened the index-23 branch. The Cunningham Project lists the factors used here for
indices 11 and 19 at exponents 704 and 1216.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt

The index 31 forces at least five repeated odd primes when 11 does not divide n. The
factorization record for 2^1984+1 supplies the integer candidates. The proof checks the
needed identities and a Lucas certificate for the 35-digit factor, with the modular
exponentiation method of @intellicoins1 (5f5f1871cf).
https://factordb.com/index.php?id=1000000000012152008

For the full number 2^a+1, including its composite-index layers, the four-prime branch
has at most one prime factor congruent to 2 modulo 3 other than the fixed prime
67280421310721. This uses the exclusion of 5, 13, 23 and 31 as divisors of a.
Every such prime factor exceeds 30000. The small-order test checks 24 candidates.

Write a=64m. Any such nonfixed prime does not divide m. When 67280421310721 does
not divide m, its exponent in (2^a+1)/(2^64+1) is even and it is a base-two
Wieferich prime.

When Q=67280421310721 divides m, Q^2 does not divide m. In this case there exists a
unique nonfixed prime congruent to 2 modulo 3. The order of -B modulo this prime is Q,
its valuation in the quotient is odd, and 256Q divides p-1. For any odd m and any
prime factor p of 2^(64m)+1, the order e of -B satisfies 256e dividing p-1.
The one-layer complementary prime argument also occurs in @AlfredMelson's
fresh_prime (349fbeca3b). The Q-adic bound and the exact order use all the layers.

Every prime divisor of 2^a+1 in the four-repeated-prime branch is at least 46337.
If a repeated odd prime r other than Q divides 2^a+1, the repeated primes are exactly
Q, 137089, r, and a prime t between 3777 and 19563. Among these only Q and r divide
2^a+1. When r is at least one billion, the upper bound for t improves to 13754.

For the full branch with at most 20 repeated odd primes, the Q-adic valuation of m
is at most the number of repeated odd primes minus three and in particular at most 17.
Successive Q-power layers supply distinct repeated odd primes with different orders.

The full sieve strengthens the general lower bound to an exact least prime factor of
274177. The proof tests 1070 possible multiples of 256 for p-1 and uses seventeen
additional odd-index layers. Three of the numerical blocks were located in FactorDB.
The individual sources and earlier work in a different branch are credited below.

If Q divides m, the quotient (B^m+1)/(B^Q+1) is squarefree, is coprime to B^Q+1
and to m/Q, and all its prime factors are congruent to 1 modulo 3. Earlier work by
@Ilya Baklanov (6a8441d8fe) establishes a coprimality theorem in the branch with at
most two repeated odd primes and much larger binary valuation of a.
-/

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

/- Prime divisors of the F6 binary index. A bounded order sieve excludes all small 2-mod-3 suppliers outside indices 13, 23 and 31. The order of -2^64
distinguishes different prime indices. The thickness test, combined with the
fixed repeated primes, permits at most one new large binary supplier in total.
The order and supplier reductions use the prior work by @mfmiami and the
other authors credited in the F6 parent chain. -/

namespace F64AllPrimeGate
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)

abbrev B : ℕ := 2^64
def layer (d : ℕ) := (B^d+1)/(B+1)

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


theorem layer_eq {d : ℕ} (odd : Odd d) : (B+1)*layer d = B^d+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow B 1

private theorem geom {d : ℕ} (od : Odd d) : (layer d : ℤ) = ∑ i ∈ range d, (-(B:ℤ))^i := by
  have eq : ((B:ℤ)+1)*(layer d:ℤ)=(B:ℤ)^d+1 := by exact_mod_cast layer_eq od
  have series := mul_geom_sum (-(B:ℤ)) d
  rw [od.neg_pow] at series
  apply mul_left_cancel₀ (by norm_num [B] : (B:ℤ)+1≠0)
  linear_combination eq + series

theorem source_order {p d : ℕ} (pp : p.Prime) (pd : d.Prime) (od : Odd d)
    (cop : d.Coprime (B+1)) (div : p∣layer d) :
    orderOf (-(B:ZMod p)) = d ∧ ¬p∣B+1 := by
  let _ : Fact d.Prime := ⟨pd⟩
  have lp := (ZMod.natCast_eq_zero_iff (layer d) p).mpr div
  have sumEq := congrArg (Int.castRingHom (ZMod p)) (geom od)
  have cast : (layer d : ZMod p) = ∑ i ∈ range d, (-(B:ZMod p))^i := by
    simpa [show (B:ZMod p)=(18446744073709551616:ZMod p) by norm_num [B]] using sumEq
  have apart : -(B:ZMod p) ≠ 1 := by
    intro root
    rw [root] at cast
    have zero : (d:ZMod p)=0 := by simpa [lp] using cast.symm
    have pdv := (ZMod.natCast_eq_zero_iff d p).mp zero
    have fb : ((B+1:ℕ):ZMod p)=0 := by push_cast; linear_combination -root
    have fd := (ZMod.natCast_eq_zero_iff (B+1) p).mp fb
    exact pp.not_dvd_one (cop ▸ Nat.dvd_gcd pdv fd)
  have seed : p ∣ B^d+1 := by rw [←layer_eq od]; exact div.trans (dvd_mul_left _ _)
  have z := (ZMod.natCast_eq_zero_iff (B^d+1) p).mpr seed
  push_cast at z
  have root : (-(B:ZMod p))^d = 1 := by rw [od.neg_pow]; linear_combination -z
  refine ⟨orderOf_eq_prime root apart,?_⟩
  intro fd
  have f := (ZMod.natCast_eq_zero_iff (B+1) p).mpr fd
  push_cast at f
  exact apart (by linear_combination -f)

def eligible (a d : ℕ) := d.Prime ∧ d≠2 ∧ d≠13 ∧ d≠23 ∧ d≠31 ∧ d.Coprime (B+1) ∧ d∣a

private def sieve : List ℕ := [2,5,11,26,35,62,74,77,89,92,95,104,107,110,119,125,140,149,152,155,167,182,200,221]

private theorem screen (k : ℕ) (kl : k<235) (pp : (128*k+1).Prime) (res : (128*k+1)%3=2) :
    k∈sieve := by
  have high : 173 < 128*k+1 := by omega
  have clean := pp.coprime_iff_not_dvd.mpr (fun dv : 128*k+1 ∣ Nat.factorial 173 =>
    (Nat.not_le.mpr high) (pp.dvd_factorial.mp dv))
  have cert : (List.range 235).all (fun i => decide ((128*i+1)%3=2 →
      Nat.Coprime (128*i+1) (Nat.factorial 173) → i∈sieve)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert k (List.mem_range.mpr kl)) res clean

private theorem sieve_check : sieve.all (fun k => k.primeFactorsList.all (fun d => decide
    (d=2 ∨ d=13 ∨ d=23 ∨ d=31 ∨ ¬(128*k+1)∣B^d+1))) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem cutoff (p d : ℕ) (pp : p.Prime) (res : p%3=2) (pd : d.Prime)
    (d2 : d≠2) (d13 : d≠13) (d23 : d≠23) (d31 : d≠31) (per : 128*d∣p-1)
    (seed : p∣B^d+1) : 30000<p := by
  by_contra! small
  let k := (p-1)/128
  obtain ⟨j,hj⟩ := per
  have mult : p-1=128*(d*j) := by simpa only [Nat.mul_assoc] using hj
  have eqk : k=d*j := by dsimp [k]; rw [mult]; simp
  have primegt := pp.two_le
  have pe : 128*k+1=p := by rw [eqk]; omega
  have kp : 0<k := by omega
  have kl : k<235 := by omega
  have dk : d∈k.primeFactorsList := List.mem_toFinset.mp (by
    simpa only [Nat.toFinset_factors] using pd.mem_primeFactors (show d∣k from ⟨j,eqk⟩) kp.ne')
  have ks := screen k kl (pe.symm ▸ pp) (pe.symm ▸ res)
  have evaluated := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sieve_check k ks) d dk)
  rw [pe] at evaluated
  rcases evaluated with h | h | h | h | no
  · exact d2 h
  · exact d13 h
  · exact d23 h
  · exact d31 h
  · exact no seed

set_option maxRecDepth 4000 in
theorem large_supplier {p a d : ℕ} (ha : a%128=64) (hd : eligible a d)
    (pp : p.Prime) (div : p∣layer d) (res : p%3=2) :
    30000<p ∧ p≠67280421310721 ∧ p≠137089 ∧ p∣2^a+1 ∧ orderOf (-(B:ZMod p))=d := by
  obtain ⟨pd,d2,d13,d23,d31,cop,dv⟩ := hd
  have od := pd.odd_of_ne_two d2
  obtain ⟨ord,no⟩ := source_order pp pd od cop div
  have sd : p ∣ B^d+1 := by rw [←layer_eq od]; exact div.trans (dvd_mul_left _ _)
  have no2 : ¬2 ∣ B^d+1 := by
    have tw : 2∣B^d := (by decide : 2∣B).trans (dvd_pow_self B pd.ne_zero)
    omega
  have gt : 2<p := by
    have two := pp.two_le
    by_contra! bad
    exact no2 ((show p=2 by omega) ▸ sd)
  let _ : Fact p.Prime := ⟨pp⟩
  have neq : -(B:ZMod p) ≠ 0 := by
    intro zero
    rw [zero,orderOf_zero] at ord
    have := pd.two_le
    omega
  have dd : d ∣ p-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one neq
  have seed0 : p∣2^(64*d)+1 := by simpa only [B,pow_mul] using sd
  have pdv := direct_order_dvd (k:=6) pp gt (show 2^6∣64*d from dvd_mul_right _ _) seed0
  norm_num at pdv
  have cop2 : Nat.Coprime 2 d := ((Nat.coprime_primes Nat.prime_two pd).mpr d2.symm)
  have cop128 : Nat.Coprime 128 d := (cop2.pow_left 7)
  have both := cop128.mul_dvd_of_dvd_of_dvd pdv dd
  have cop64 : Nat.Coprime 64 d := (cop2.pow_left 6)
  exact ⟨cutoff p d pp res pd d2 d13 d23 d31 both sd,fun e=>no (e ▸ (by decide : 67280421310721∣B+1)),by omega,
    seed0.trans (extend ha cop64 dv),ord⟩

/-- Any two mod-three suppliers found at eligible prime indices are identical.
Their indices agree too. -/
theorem uniqueness {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p) (five : 5∣n)
    (ha : padicValNat 2 n%128=64) (bm : 67280421310721∈S) (mm : 137089∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (card : S.card≤4)
    {d e p q : ℕ} (hd : eligible (padicValNat 2 n) d) (he : eligible (padicValNat 2 n) e)
    (pp : p.Prime) (qp : q.Prime) (pl : p∣layer d) (ql : q∣layer e)
    (pr : p%3=2) (qr : q%3=2) : p=q ∧ d=e := by
  let a := padicValNat 2 n
  change a%128=64 at ha
  have two : 2∣n := dvd_of_one_le_padicValNat (show 1≤a by omega)
  obtain ⟨K,K',P,hP,hK,_,_,bal,mem⟩ := setup7 hn hS two
  obtain ⟨_,S5,S2,_,_,_,_,_⟩ := facts hP hK bal
  have small (s : ℕ) (lt : s<128) : s∉S := fun h => (Nat.not_le.mpr lt) (dom s h)
  have m5 := (mem 5).mpr ⟨by norm_num,by decide,five,small _ (by decide)⟩
  have forced (s : ℕ) (sp:s.Prime) (lb:30000<s) (div:s∣2^a+1) (res:s%3=2) : s∈S := by
    by_contra out
    have same := S2 3 (by norm_num) (by decide) (small _ (by decide)) s (S5 s sp (by omega) out div)
      5 m5 (by omega) (by decide)
    omega
  obtain ⟨pb,p1,p2,pseed,po⟩ := large_supplier ha hd pp pl pr
  obtain ⟨qb,q1,q2,qseed,qo⟩ := large_supplier ha he qp ql qr
  have eqp : p=q := by
    by_contra ne
    exact (not_le_of_gt thick) (thin_four (forced p pp pb pseed pr) (forced q qp qb qseed qr)
      bm mm card pb qb ne p1 p2 q1 q2)
  exact ⟨eqp,po.symm.trans (eqp ▸ qo)⟩

end F64AllPrimeGate
#print axioms F64AllPrimeGate.source_order
#print axioms F64AllPrimeGate.large_supplier
#print axioms F64AllPrimeGate.uniqueness

/- In the four-repeated-prime F6 branch every large eligible cyclotomic
layer has even valuation at every prime congruent to two modulo three. -/

namespace F64AllPrimeParity
open Finset F64AllPrimeGate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem residue {d : ℕ} (od : Odd d) : layer d % 3 = 1 := by
  have eq := congrArg (fun k : ℕ => k%3) (layer_eq od)
  change ((B+1)*layer d)%3 = (B^d+1)%3 at eq
  have power : (B^d)%3=1 := by
    rw [Nat.pow_mod,(by decide : B%3=1),one_pow]
    decide
  rw [Nat.mul_mod,show (B+1)%3=2 by decide,Nat.add_mod,power] at eq
  omega

private theorem complementary {t p : ℕ} (rt : t%3=1) (pp : p.Prime) (pr : p%3=2)
    (od : Odd (t.factorization p)) : ∃q:ℕ,q.Prime ∧ q∣t ∧ q%3=2 ∧ q≠p := by
  let u := t / p^(t.factorization p)
  have de := Nat.ordProj_mul_ordCompl_eq_self t p
  change p^(t.factorization p)*u=t at de
  have square : (p^2)%3=1 := by rw [Nat.pow_mod,pr]
  have exponent : (p^(t.factorization p))%3=2 := by
    obtain ⟨j,hj⟩ := od
    rw [hj,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,square,one_pow,pr]
    decide
  have remainder : u%3=2 := by
    have eq := congrArg (fun k:ℕ=>k%3) de
    change (p^(t.factorization p)*u)%3 = t%3 at eq
    rw [Nat.mul_mod,exponent,rt] at eq
    omega
  obtain ⟨q,qp,qu,qr⟩ := exists_prime_mod3 u remainder
  have dv : u∣t := de ▸ dvd_mul_left _ _
  have no := Nat.not_dvd_ordCompl pp (show t≠0 by omega)
  refine ⟨q,qp,qu.trans dv,qr,?_⟩
  rintro rfl
  exact no qu

theorem even_valuations {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p) (five : 5∣n)
    (ha : padicValNat 2 n%128=64) (bm : 67280421310721∈S) (mm : 137089∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (card : S.card≤4)
    {d p : ℕ} (hd : eligible (padicValNat 2 n) d) (pp : p.Prime) (pr : p%3=2) :
    Even ((layer d).factorization p) := by
  by_cases dp : p∣layer d
  · by_contra no
    have pd := hd.1
    have good := residue (pd.odd_of_ne_two hd.2.1)
    obtain ⟨q,qp,dq,qr,ne⟩ := complementary good pp pr (Nat.not_even_iff_odd.mp no)
    exact ne (uniqueness hn hS dom five ha bm mm thick card hd hd qp pp dq dp qr pr).1
  · simp [Nat.factorization_eq_zero_of_not_dvd dp]

/-- A prime congruent to 2 modulo 3 in an eligible large-index layer is a
base-two Wieferich prime. The entire period 128*d divides p-1. -/
theorem wieferich {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p) (five : 5∣n)
    (ha : padicValNat 2 n%128=64) (bm : 67280421310721∈S) (mm : 137089∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (card : S.card≤4)
    {d p : ℕ} (hd : eligible (padicValNat 2 n) d) (pp : p.Prime) (pr : p%3=2)
    (pl : p∣layer d) :
    30000<p ∧ 128*d ∣ p-1 ∧ 2^(p-1) ≡ 1 [MOD p^2] := by
  have pd := hd.1
  have od := pd.odd_of_ne_two hd.2.1
  have eq := layer_eq od
  have nz : layer d ≠ 0 := by intro z; rw [z,mul_zero] at eq; omega
  obtain ⟨k,ek⟩ := even_valuations hn hS dom five ha bm mm thick card hd pp pr
  have positive := (pp.dvd_iff_one_le_factorization nz).mp pl
  have square : p^2∣layer d := (pp.pow_dvd_iff_le_factorization nz).mpr (by omega)
  have divides : p^2∣B^d+1 := eq ▸ square.trans (dvd_mul_left _ _)
  have zero := (ZMod.natCast_eq_zero_iff (B^d+1) (p^2)).mpr divides
  have full : (2 : ZMod (p^2))^(64*d) = -1 := by
    push_cast at zero
    rw [pow_mul]
    exact eq_neg_of_add_eq_zero_left zero
  have doubled : (2 : ZMod (p^2))^(128*d) = 1 := by
    rw [show 128*d=(64*d)*2 by ring,pow_mul,full]
    norm_num
  obtain ⟨big,_,_,seed,ord⟩ := large_supplier ha hd pp pl pr
  have per := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.direct_order_dvd
    (k:=6) pp (by omega) (show 2^6∣padicValNat 2 n by norm_num; omega) seed
  norm_num at per
  let _ : Fact p.Prime := ⟨pp⟩
  have neq : -(B:ZMod p) ≠ 0 := by
    intro z
    rw [z,orderOf_zero] at ord
    have := pd.two_le
    omega
  have dd : d∣p-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one neq
  have cop2 : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two pd).mpr hd.2.1.symm
  have cop : Nat.Coprime 128 d := cop2.pow_left 7
  have period := cop.mul_dvd_of_dvd_of_dvd per dd
  refine ⟨big,period,?_⟩
  obtain ⟨j,pj⟩ := period
  have last : (2 : ZMod (p^2))^(p-1) = 1 := by rw [pj,pow_mul,doubled,one_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using last)

end F64AllPrimeParity
#print axioms F64AllPrimeParity.residue
#print axioms F64AllPrimeParity.even_valuations
#print axioms F64AllPrimeParity.wieferich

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
set_option exponentiation.threshold 3000 in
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
#print axioms F64ThirtyOne.catalyst
#print axioms F64ThirtyOne.fifth

/- A sieve for all direct binary suppliers, including those with composite
odd order. At cardinality four the exclusions of 5, 13, 23 and 31 guarantee
that the odd part of the binary exponent is coprime to their product. This
uses the F6 order and supplier lemmas credited in the parent reductions. -/

namespace F64BinarySuppliers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)
abbrev B : ℕ := 2^64
def basis : ℕ := 2*5*13*23*31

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


private def sieve : List ℕ := [2,5,11,26,35,62,74,77,89,92,95,104,107,110,119,125,140,149,152,155,167,182,200,221]

private theorem screen (k : ℕ) (kl : k<235) (pp : (128*k+1).Prime) (res : (128*k+1)%3=2) :
    k∈sieve := by
  have high : 173 < 128*k+1 := by omega
  have clean := pp.coprime_iff_not_dvd.mpr (fun dv : 128*k+1 ∣ Nat.factorial 173 =>
    (Nat.not_le.mpr high) (pp.dvd_factorial.mp dv))
  have cert : (List.range 235).all (fun i => decide ((128*i+1)%3=2 →
      Nat.Coprime (128*i+1) (Nat.factorial 173) → i∈sieve)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert k (List.mem_range.mpr kl)) res clean

private def gateMass := basis^9
private def filteredPeriod (k : ℕ) := (2*k) / Nat.gcd (2*k) gateMass

private theorem rows : sieve.all (fun k => decide (Odd (filteredPeriod k) ∧
    2*k ∣ filteredPeriod k * gateMass ∧ ¬(128*k+1) ∣ B^(filteredPeriod k)+1)) = true := by decide +kernel

theorem clean {a : ℕ} (no5 : ¬5∣a) (no13 : ¬13∣a) (no23 : ¬23∣a) (no31 : ¬31∣a)
    {s : ℕ} (od : Odd s) (shape : a=64*s) : Nat.Coprime s basis := by
  have no (d : ℕ) (nd : ¬d∣a) : ¬d∣s := fun ds=>nd (shape ▸ ds.trans (dvd_mul_left _ _))
  have cop {d : ℕ} (pd : d.Prime) (nd : ¬d∣a) := (pd.coprime_iff_not_dvd.mpr (no d nd)).symm
  unfold basis
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨Nat.coprime_two_right.mpr od,cop (by decide) no5⟩,cop (by decide) no13⟩,cop (by decide) no23⟩,cop (by decide) no31⟩

theorem large {a p s : ℕ} (od : Odd s) (shape : a=64*s) (clean : Nat.Coprime s basis)
    (pp : p.Prime) (pr : p%3=2) (seed : p∣2^a+1) : 30000<p := by
  have az : a ≠ 0 := by have := od.pos; omega
  have no2 : ¬2∣2^a+1 := by have d := dvd_pow_self 2 az; omega
  have gt : 2<p := by
    have two := pp.two_le
    by_contra! bad
    exact no2 ((show p=2 by omega) ▸ seed)
  let _ : Fact p.Prime := ⟨pp⟩
  let x := -(B:ZMod p)
  have root : x^s=1 := by
    have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr seed
    rw [shape,pow_mul] at z
    push_cast at z
    dsimp only [x]
    rw [od.neg_pow]
    linear_combination -z
  let r := orderOf x
  have rs : r∣s := orderOf_dvd_of_pow_eq_one root
  have hh := direct_order_dvd (k:=6) pp gt (show 2^6∣a from shape ▸ dvd_mul_right _ _) seed
  norm_num at hh
  by_contra! lo
  obtain ⟨k,hk⟩ := hh
  have pe : 128*k+1=p := by omega
  have kl : k<235 := by omega
  have sk := screen k kl (pe.symm ▸ pp) (pe.symm ▸ pr)
  obtain ⟨odd,div,never⟩ := of_decide_eq_true (List.all_eq_true.mp rows k sk)
  rw [pe] at never
  have nonzero : (2:ZMod p)≠0 := by
    intro zero
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact (Nat.not_le.mpr gt) (Nat.le_of_dvd (by decide) dv)
  have fermat := ZMod.pow_card_sub_one_eq_one nonzero
  rw [hk] at fermat
  have power : x^(2*k)=1 := by
    have ev : Even (2*k) := ⟨k,by omega⟩
    dsimp only [x]
    rw [ev.neg_pow]
    rw [show (B:ZMod p)=(2:ZMod p)^64 by simp only [B,Nat.cast_pow,Nat.cast_ofNat]]
    rw [←pow_mul,show 64*(2*k)=128*k by ring]
    exact fermat
  have rk : r∣2*k := orderOf_dvd_of_pow_eq_one power
  have cop : r.Coprime gateMass := (clean.pow_right 9).of_dvd_left rs
  have rd := cop.dvd_of_dvd_mul_right (rk.trans div)
  obtain ⟨j,jr⟩ : r∣filteredPeriod k := rd
  have z : x^(filteredPeriod k)=1 := by rw [jr,pow_mul,pow_orderOf_eq_one,one_pow]
  change (-(B:ZMod p))^(filteredPeriod k)=1 at z
  rw [odd.neg_pow] at z
  apply never
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  linear_combination -z

theorem at_most_one {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p) (five : 5∣n)
    (ha : padicValNat 2 n%128=64) (bm : 67280421310721∈S) (mm : 137089∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (card : S.card≤4)
    (no5 : ¬5∣padicValNat 2 n) (no13 : ¬13∣padicValNat 2 n)
    (no23 : ¬23∣padicValNat 2 n) (no31 : ¬31∣padicValNat 2 n)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pr : p%3=2) (qr : q%3=2)
    (ps : p∣2^padicValNat 2 n+1) (qs : q∣2^padicValNat 2 n+1)
    (np : p≠67280421310721) (nq : q≠67280421310721) : p=q ∧ 30000<p := by
  let a := padicValNat 2 n
  change a%128=64 at ha
  let s := 2*(a/128)+1
  have od : Odd s := ⟨a/128,rfl⟩
  have shape : a=64*s := by dsimp [s]; omega
  have tidy := clean no5 no13 no23 no31 od shape
  have pb := large od shape tidy pp pr ps
  have qb := large od shape tidy qp qr qs
  have two : 2∣n := dvd_of_one_le_padicValNat (show 1≤a by omega)
  obtain ⟨K,K',P,hP,hK,_,_,bal,mem⟩ := setup7 hn hS two
  obtain ⟨_,S5,S2,_,_,_,_,_⟩ := facts hP hK bal
  have small (s : ℕ) (lt : s<128) : s∉S := fun h => (Nat.not_le.mpr lt) (dom s h)
  have m5 := (mem 5).mpr ⟨by norm_num,by decide,five,small _ (by decide)⟩
  have forced (s : ℕ) (sp:s.Prime) (lb:30000<s) (div:s∣2^a+1) (res:s%3=2) : s∈S := by
    by_contra out
    have same := S2 3 (by norm_num) (by decide) (small _ (by decide)) s (S5 s sp (by omega) out div)
      5 m5 (by omega) (by decide)
    omega
  refine ⟨?_,pb⟩
  by_contra ne
  exact (not_le_of_gt thick) (thin_four (forced p pp pb ps pr) (forced q qp qb qs qr)
    bm mm card pb qb ne np (by omega) nq (by omega))

end F64BinarySuppliers
#print axioms F64BinarySuppliers.large
#print axioms F64BinarySuppliers.at_most_one

/- Global valuation restrictions for a four-prime F6 support. A nonfixed
binary supplier p congruent to two modulo three cannot divide the odd binary
index. The proof uses lifting the exponent on the last p-th power layer. -/

namespace F64GlobalValuation
open Finset F64BinarySuppliers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

abbrev Q : ℕ := 67280421310721
def quotient (x m : ℕ) := (x^m+1)/(x+1)
def Unique (m p : ℕ) := ∀q:ℕ,q.Prime → q%3=2 → q∣B^m+1 → q≠Q → q=p

private theorem qeq (x : ℕ) {m : ℕ} (od : Odd m) : (x+1)*quotient x m=x^m+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow x 1

private theorem positive (x : ℕ) {m : ℕ} (od : Odd m) : quotient x m≠0 := by
  intro bad
  have eq := qeq x od
  rw [bad,mul_zero] at eq
  omega

private theorem geom (x : ℕ) {m : ℕ} (od : Odd m) :
    (quotient x m : ℤ) = ∑ i ∈ range m, (-(x:ℤ))^i := by
  have eq : ((x:ℤ)+1)*(quotient x m:ℤ)=(x:ℤ)^m+1 := by exact_mod_cast qeq x od
  have s := mul_geom_sum (-(x:ℤ)) m
  rw [od.neg_pow] at s
  apply mul_left_cancel₀ (by positivity : (x:ℤ)+1≠0)
  linear_combination eq + s

theorem index_of_common_factor {g x m:ℕ} (od:Odd m) (root:g∣x+1) (layer:g∣quotient x m) : g∣m := by
  have zz := (ZMod.natCast_eq_zero_iff (x+1) g).mpr root
  push_cast at zz
  have on : -(x:ZMod g)=1 := by linear_combination -zz
  have val := (ZMod.natCast_eq_zero_iff (quotient x m) g).mpr layer
  have s : (quotient x m : ZMod g) = ∑i∈range m,(-(x:ZMod g))^i := by
    simpa using congrArg (Int.castRingHom (ZMod g)) (geom x od)
  rw [on] at s
  exact (ZMod.natCast_eq_zero_iff m g).mp (by simpa [val] using s.symm)

private theorem residue {x k:ℕ} (r:x%3=1) (od:Odd k) : quotient x k%3=1 := by
  have eq := congrArg (fun n:ℕ=>n%3) (qeq x od)
  change ((x+1)*quotient x k)%3=(x^k+1)%3 at eq
  have po : (x^k)%3=1 := by rw [Nat.pow_mod,r,one_pow]; decide
  have xp : (x+1)%3=2 := by rw [Nat.add_mod,r]
  rw [Nat.mul_mod,xp,Nat.add_mod,po] at eq
  omega

private theorem complementary {t p : ℕ} (rt : t%3=1) (pp : p.Prime) (pr : p%3=2)
    (od : Odd (t.factorization p)) : ∃q:ℕ,q.Prime ∧ q∣t ∧ q%3=2 ∧ q≠p := by
  let u := t / p^(t.factorization p)
  have de := Nat.ordProj_mul_ordCompl_eq_self t p
  change p^(t.factorization p)*u=t at de
  have square : (p^2)%3=1 := by rw [Nat.pow_mod,pr]
  have exponent : (p^(t.factorization p))%3=2 := by
    obtain ⟨j,hj⟩ := od
    rw [hj,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,square,one_pow,pr]
    decide
  have remainder : u%3=2 := by
    have eq := congrArg (fun k:ℕ=>k%3) de
    change (p^(t.factorization p)*u)%3 = t%3 at eq
    rw [Nat.mul_mod,exponent,rt] at eq
    omega
  obtain ⟨q,qp,qu,qr⟩ := exists_prime_mod3 u remainder
  have dv : u∣t := de ▸ dvd_mul_left _ _
  have no := Nat.not_dvd_ordCompl pp (show t≠0 by omega)
  refine ⟨q,qp,qu.trans dv,qr,?_⟩
  rintro rfl
  exact no qu

theorem no_self {m p : ℕ} (om : Odd m) (pp : p.Prime) (big : 30000<p) (np : p≠Q)
    (seed : p∣B^m+1) (res : p%3=2) (unique : Unique m p) : ¬p∣m := by
  let _ : Fact p.Prime := ⟨pp⟩
  have op := pp.odd_of_ne_two (by omega)
  rintro ⟨t,mt⟩
  have ot := (Nat.odd_mul.mp (mt ▸ om)).2
  let x := B^t
  have eqPow : x^p=B^m := by dsimp [x]; rw [←pow_mul,mt,Nat.mul_comm t p]
  have seed' : p∣x^p+1 := by rwa [eqPow]
  have z := (ZMod.natCast_eq_zero_iff (x^p+1) p).mpr seed'
  push_cast at z
  rw [ZMod.pow_card] at z
  have inner : p ∣ x+1 := (ZMod.natCast_eq_zero_iff (x+1) p).mp (by push_cast; exact z)
  have noX : ¬p∣x := by
    intro dv
    have y := (ZMod.natCast_eq_zero_iff x p).mpr dv
    have one : (1:ZMod p)=0 := by simpa [y] using z
    exact one_ne_zero one
  have lte := padicValNat.pow_add_pow (x:=x) (y:=1) op inner noX (n:=p) op
  rw [one_pow,padicValNat.self pp.one_lt] at lte
  rw [←qeq x op,padicValNat.mul (by omega : x+1≠0) (positive x op)] at lte
  have val : (quotient x p).factorization p=1 := by rw [Nat.factorization_def _ pp]; omega
  have xmod : x%3=1 := by
    dsimp [x]
    rw [Nat.pow_mod,show B%3=1 by decide,one_pow]
    decide
  obtain ⟨q,qp,qd,qr,ne⟩ := complementary (residue xmod op) pp res (by rw [val]; decide)
  have into : quotient x p ∣ B^m+1 := by rw [←eqPow,←qeq x op]; exact dvd_mul_left _ _
  have qfixed : q≠Q := by
    intro eq
    have qb : Q ∣ B+1 := by decide
    have qX : Q ∣ x+1 := qb.trans (by simpa [x] using ot.nat_add_dvd_pow_add_pow B 1)
    have dp := index_of_common_factor op qX (eq ▸ qd)
    rcases (Nat.dvd_prime pp).mp dp with one | same
    · exact (by decide : Q≠1) one
    · exact np same.symm
  exact ne (unique q qp qr (qd.trans into) qfixed)

theorem even_layer {m p : ℕ} (om : Odd m) (pp : p.Prime) (res : p%3=2)
    (unique : Unique m p) (off : ¬Q∣m) : Even ((quotient B m).factorization p) := by
  by_contra no
  obtain ⟨q,qp,qd,qr,ne⟩ := complementary (residue (by decide : B%3=1) om) pp res (Nat.not_even_iff_odd.mp no)
  have into : quotient B m ∣ B^m+1 := by rw [←qeq B om]; exact dvd_mul_left _ _
  have nq : q≠Q := fun e => off (index_of_common_factor om (by decide : Q∣B+1) (e ▸ qd))
  exact ne (unique q qp qr (qd.trans into) nq)

private theorem wieferich_from_square {a p : ℕ} (pp : p.Prime) (gt : 2<p) (off : ¬p∣a)
    (square : p^2 ∣ 2^a+1) : 2^(p-1) ≡ 1 [MOD p^2] := by
  let r := orderOf (2:ZMod (p^2))
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) (p^2)).mpr square
  push_cast at zero
  have neg : (2:ZMod (p^2))^a = -1 := eq_neg_of_add_eq_zero_left zero
  have twice : (2:ZMod (p^2))^(a*2)=1 := by rw [pow_mul,neg]; norm_num
  have rl : r∣a*2 := orderOf_dvd_of_pow_eq_one twice
  have no2 : ¬p∣2 := fun d=>(Nat.not_le.mpr gt) (Nat.le_of_dvd (by decide) d)
  have pcop := (pp.coprime_iff_not_dvd.mpr (fun dv=>(pp.dvd_mul.mp dv).elim off no2)).symm
  have cop : r.Coprime p := pcop.of_dvd_left rl
  have twop := (pp.coprime_iff_not_dvd.mpr no2).symm
  have euler := Nat.ModEq.pow_totient (twop.pow_right 2)
  rw [Nat.totient_prime_pow_succ pp 1,pow_one] at euler
  have ep : (2:ZMod (p^2))^(p*(p-1))=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr euler
  have next : r∣p-1 := cop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one ep)
  obtain ⟨j,hj⟩ := next
  have final : (2:ZMod (p^2))^(p-1)=1 := by rw [hj,pow_mul,pow_orderOf_eq_one,one_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using final)

theorem global_wieferich {m p : ℕ} (qPrime : Q.Prime) (om : Odd m) (pp : p.Prime) (big : 30000<p)
    (np : p≠Q) (res : p%3=2) (seed : p∣B^m+1) (unique : Unique m p)
    (off : ¬Q∣m) : 2^(p-1) ≡ 1 [MOD p^2] := by
  have no : ¬p∣B+1 := by
    intro dv
    rw [show B+1=274177*Q by decide] at dv
    rcases pp.dvd_mul.mp dv with one | two
    · have eq := (Nat.prime_dvd_prime_iff_eq pp (by norm_num1 : Nat.Prime 274177)).mp one
      omega
    · exact np ((Nat.prime_dvd_prime_iff_eq pp qPrime).mp two)
  have qb : p∣quotient B m := (pp.dvd_mul.mp ((qeq B om).symm ▸ seed)).resolve_left no
  have pos := (pp.dvd_iff_one_le_factorization (positive B om)).mp qb
  obtain ⟨k,ek⟩ := even_layer om pp res unique off
  have sq := (pp.pow_dvd_iff_le_factorization (positive B om)).mpr (show 2≤(quotient B m).factorization p by omega)
  have full : p^2∣B^m+1 := (qeq B om) ▸ sq.trans (dvd_mul_left _ _)
  have nd : ¬p∣64*m := fun d => (pp.dvd_mul.mp d).elim
    (fun h=>(by omega : ¬p≤64) (Nat.le_of_dvd (by decide) h)) (no_self om pp big np seed res unique)
  exact wieferich_from_square pp (by omega) nd (by simpa only [B,pow_mul] using full)

theorem unitary_consequences {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p) (five : 5∣n)
    (ha : padicValNat 2 n%128=64) (bm : Q∈S) (mm : 137089∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (card : S.card≤4)
    (no5 : ¬5∣padicValNat 2 n) (no13 : ¬13∣padicValNat 2 n)
    (no23 : ¬23∣padicValNat 2 n) (no31 : ¬31∣padicValNat 2 n)
    {m p : ℕ} (shape : padicValNat 2 n=64*m)
    (pp : p.Prime) (res : p%3=2) (seed : p∣2^padicValNat 2 n+1) (np : p≠Q) :
    30000<p ∧ ¬p∣m ∧ (¬Q∣m → Even ((quotient B m).factorization p) ∧ 2^(p-1)≡1 [MOD p^2]) := by
  have full : B^m+1=2^padicValNat 2 n+1 := by rw [shape,pow_mul]
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  have one (q r : ℕ) := at_most_one (p:=q) (q:=r) hn hS dom five ha bm mm thick card no5 no13 no23 no31
  have uniq : Unique m p := fun q qp qr qd nq => (one q p qp pp qr res (full ▸ qd) seed nq np).1
  have big := (one p p pp pp res res seed seed np np).2
  have ps : p∣B^m+1 := by rwa [full]
  exact ⟨big,no_self om pp big np ps res uniq,fun off =>
    ⟨even_layer om pp res uniq off,global_wieferich ((hS Q).mp bm).1 om pp big np res ps uniq off⟩⟩

end F64GlobalValuation
#print axioms F64GlobalValuation.no_self
#print axioms F64GlobalValuation.even_layer
#print axioms F64GlobalValuation.global_wieferich
#print axioms F64GlobalValuation.unitary_consequences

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
#print axioms F64Order256.period

/- The fixed Fermat prime Q can occur only once in the odd binary index.
Two successive Q-th power quotients would generate distinct nonfixed
prime divisors congruent to two modulo three. -/

namespace F64FixedDepth
open Finset F64BinarySuppliers F64GlobalValuation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

def AtMostOne (m : ℕ) := ∀p q:ℕ,p.Prime → q.Prime → p%3=2 → q%3=2 →
  p∣B^m+1 → q∣B^m+1 → p≠Q → q≠Q → p=q

private theorem qeq (x : ℕ) {m : ℕ} (od : Odd m) : (x+1)*quotient x m=x^m+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow x 1

private theorem positive (x : ℕ) {m : ℕ} (od : Odd m) : quotient x m≠0 := by
  intro bad
  have eq := qeq x od
  rw [bad,mul_zero] at eq
  omega

private theorem residue {x k:ℕ} (r:x%3=1) (od:Odd k) : quotient x k%3=1 := by
  have eq := congrArg (fun n:ℕ=>n%3) (qeq x od)
  change ((x+1)*quotient x k)%3=(x^k+1)%3 at eq
  have po : (x^k)%3=1 := by rw [Nat.pow_mod,r,one_pow]; decide
  have xp : (x+1)%3=2 := by rw [Nat.add_mod,r]
  rw [Nat.mul_mod,xp,Nat.add_mod,po] at eq
  omega

private theorem complementary {t p : ℕ} (rt : t%3=1) (pp : p.Prime) (pr : p%3=2)
    (od : Odd (t.factorization p)) : ∃q:ℕ,q.Prime ∧ q∣t ∧ q%3=2 ∧ q≠p := by
  let u := t / p^(t.factorization p)
  have de := Nat.ordProj_mul_ordCompl_eq_self t p
  change p^(t.factorization p)*u=t at de
  have square : (p^2)%3=1 := by rw [Nat.pow_mod,pr]
  have exponent : (p^(t.factorization p))%3=2 := by
    obtain ⟨j,hj⟩ := od
    rw [hj,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,square,one_pow,pr]
    decide
  have remainder : u%3=2 := by
    have eq := congrArg (fun k:ℕ=>k%3) de
    change (p^(t.factorization p)*u)%3 = t%3 at eq
    rw [Nat.mul_mod,exponent,rt] at eq
    omega
  obtain ⟨q,qp,qu,qr⟩ := exists_prime_mod3 u remainder
  have dv : u∣t := de ▸ dvd_mul_left _ _
  have no := Nat.not_dvd_ordCompl pp (show t≠0 by omega)
  refine ⟨q,qp,qu.trans dv,qr,?_⟩
  rintro rfl
  exact no qu


private theorem fixed_val (x : ℕ) {k t : ℕ} (ok : Odd k) (tp : t.Prime) (ot : Odd t)
    (div : t∣x+1) : (quotient x k).factorization t=k.factorization t := by
  let _ : Fact t.Prime := ⟨tp⟩
  have no : ¬t∣x := fun d => tp.not_dvd_one (by simpa using Nat.dvd_sub div d)
  have lift := padicValNat.pow_add_pow (x:=x) (y:=1) ot div no (n:=k) ok
  rw [one_pow,←qeq x ok,padicValNat.mul (by omega : x+1≠0) (positive x ok)] at lift
  rw [Nat.factorization_def _ tp,Nat.factorization_def _ tp]
  omega

private theorem witness (x : ℕ) {t : ℕ} (tp : t.Prime) (ot : Odd t) (rt : t%3=2)
    (div : t∣x+1) (res : x%3=1) : ∃p:ℕ,p.Prime ∧ p∣quotient x t ∧ p%3=2 ∧ p≠t := by
  have val := fixed_val x (k:=t) ot tp ot div
  rw [tp.factorization_self] at val
  exact complementary (residue res ot) tp rt (by rw [val]; decide)

private theorem carry (b : ℕ) {m d : ℕ} (om : Odd m) (div : d∣m) : b^d+1 ∣ b^m+1 := by
  obtain ⟨k,mk⟩ := div
  have ok := (Nat.odd_mul.mp (mk ▸ om)).2
  rw [mk,pow_mul]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (b^d) 1

private theorem source {b m t : ℕ} (om : Odd m) (tp : t.Prime) (ot : Odd t) (rt : t%3=2)
    (tb : t∣b+1) (rb : b%3=1) (dv : t∣m) :
    ∃p:ℕ,p.Prime ∧ p∣quotient b t ∧ p%3=2 ∧ p≠t ∧ p∣b^m+1 := by
  obtain ⟨p,pp,pd,pr,pn⟩ := witness b tp ot rt tb rb
  have inner : quotient b t ∣ b^t+1 := by rw [←qeq b ot]; exact dvd_mul_left _ _
  exact ⟨p,pp,pd,pr,pn,pd.trans (inner.trans (carry b om dv))⟩

theorem not_squared {b m t : ℕ} (om : Odd m) (tp : t.Prime) (ot : Odd t) (rt : t%3=2)
    (tb : t∣b+1) (rb : b%3=1)
    (one : ∀p q:ℕ,p.Prime → q.Prime → p%3=2 → q%3=2 →
      p∣b^m+1 → q∣b^m+1 → p≠t → q≠t → p=q) : ¬t^2∣m := by
  intro dv
  have first := (dvd_pow_self t (by decide : 2≠0)).trans dv
  obtain ⟨p,pp,pd,pr,pn,ps⟩ := source om tp ot rt tb rb first
  have order1 : quotient b t ∣ b^t+1 := by rw [←qeq b ot]; exact dvd_mul_left _ _
  have plus : t∣b^t+1 := tb.trans (by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow b 1)
  have res : b^t%3=1 := by rw [Nat.pow_mod,rb,one_pow]; decide
  obtain ⟨r,rp,rd,rr,rn⟩ := witness (b^t) tp ot rt plus res
  have inner : quotient (b^t) t∣(b^t)^t+1 := by rw [←qeq _ ot]; exact dvd_mul_left _ _
  have cast : (b^t)^t+1 = b^(t^2)+1 := by rw [pow_two t,pow_mul]
  have rs := rd.trans ((cast ▸ inner).trans (carry b om dv))
  have eq := one p r pp rp pr rr ps rs pn rn
  have divide := index_of_common_factor ot (pd.trans order1) (eq ▸ rd)
  exact pn ((Nat.prime_dvd_prime_iff_eq pp tp).mp divide)

theorem layer_order {b m t : ℕ} (om : Odd m) (tp : t.Prime) (ot : Odd t) (rt : t%3=2)
    (tb : t∣b+1) (rb : b%3=1) (dv : t∣m) :
    ∃p:ℕ,p.Prime ∧ p%3=2 ∧ p≠t ∧ p∣b^m+1 ∧ orderOf (-(b:ZMod p))=t ∧ t∣p-1 := by
  obtain ⟨p,pp,pd,pr,pn,ps⟩ := source om tp ot rt tb rb dv
  have first : p∣b^t+1 := by rw [←qeq b ot]; exact pd.trans (dvd_mul_left _ _)
  have z := (ZMod.natCast_eq_zero_iff (b^t+1) p).mpr first
  push_cast at z
  have root : (-(b:ZMod p))^t=1 := by rw [ot.neg_pow]; linear_combination -z
  have apart : -(b:ZMod p)≠1 := by
    intro same
    have fp : p∣b+1 := (ZMod.natCast_eq_zero_iff (b+1) p).mp (by push_cast; linear_combination -same)
    exact pn ((Nat.prime_dvd_prime_iff_eq pp tp).mp (index_of_common_factor ot fp pd))
  let _ : Fact t.Prime := ⟨tp⟩
  have ord := orderOf_eq_prime root apart
  let _ : Fact p.Prime := ⟨pp⟩
  have nx : -(b:ZMod p)≠0 := by
    intro x
    rw [x,orderOf_zero] at ord
    exact tp.ne_zero ord.symm
  exact ⟨p,pp,pr,pn,ps,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nx⟩

theorem fixed_not_squared {m : ℕ} (om : Odd m) (qp : Q.Prime) (one : AtMostOne m) : ¬Q^2∣m :=
  not_squared om qp (by decide) (by decide) (by decide : Q∣B+1) (by decide) one

theorem fixed_order {m : ℕ} (om : Odd m) (qp : Q.Prime) (one : AtMostOne m) (dv : Q∣m) :
    ∃ p:ℕ, p.Prime ∧ p%3=2 ∧ p≠Q ∧ p∣B^m+1 ∧
      orderOf (-(B:ZMod p))=Q ∧ 128*Q ∣ p-1 ∧ ¬p∣m := by
  obtain ⟨p,pp,pr,pn,ps,ord,qdiv⟩ :=
    layer_order om qp (by decide) (by decide) (by decide : Q∣B+1) (by decide) dv
  have ub := Nat.le_of_dvd (show 0<p-1 by have := pp.two_le; omega) qdiv
  have big : 30000<p := by norm_num [Q] at ub; omega
  have binary : p∣2^(64*m)+1 := by simpa only [B,pow_mul] using ps
  have dp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.direct_order_dvd
    (k:=6) pp (by omega) (show 2^6∣64*m from dvd_mul_right _ _) binary
  norm_num at dp
  have per := (show Nat.Coprime 128 Q by decide).mul_dvd_of_dvd_of_dvd dp qdiv
  have uniq : Unique m p := fun q qpr qr qs nq => one q p qpr pp qr pr qs ps nq pn
  exact ⟨p,pp,pr,pn,ps,ord,per,no_self om pp big pn ps pr uniq⟩

end F64FixedDepth
#print axioms F64FixedDepth.fixed_not_squared
#print axioms F64FixedDepth.fixed_order

/- Dichotomy for the normalized binary seed. The fixed Fermat factor Q occurs
to the first power when Q divides the index. The complementary prime then
has odd valuation, and its exact order gives a modulus of 256 Q. -/

namespace F64FixedParity
open Finset F64BinarySuppliers F64GlobalValuation F64FixedDepth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem qeq (x : ℕ) {m : ℕ} (om : Odd m) : (x+1)*quotient x m=x^m+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using om.nat_add_dvd_pow_add_pow x 1

private theorem odd_of_unique {t p:ℕ} (rt : t%3=2) (pp : p.Prime) (rp : p%3=2)
    (one : ∀q:ℕ,q.Prime → q∣t → q%3=2 → q=p) : Odd (t.factorization p) := by
  by_contra bad
  obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp bad
  let u := t / p^(t.factorization p)
  have de := Nat.ordProj_mul_ordCompl_eq_self t p
  change p^(t.factorization p)*u=t at de
  have sq : p^2%3=1 := by rw [Nat.pow_mod,rp]
  have ep : p^(t.factorization p)%3=1 := by
    rw [hj,←two_mul,pow_mul,Nat.pow_mod,sq,one_pow]
    decide
  have ur : u%3=2 := by
    have eq := congrArg (fun n:ℕ=>n%3) de
    change (p^(t.factorization p)*u)%3=t%3 at eq
    rw [Nat.mul_mod,ep,one_mul,Nat.mod_mod,rt] at eq
    exact eq
  obtain ⟨q,qp,qu,qr⟩ := exists_prime_mod3 u ur
  have eq := one q qp (qu.trans (de ▸ dvd_mul_left _ _)) qr
  have pu : p∣u := by simpa only [eq] using qu
  exact Nat.not_dvd_ordCompl pp (by omega : t≠0) pu

private theorem on_layer {m p : ℕ} (om : Odd m) (qp : Q.Prime) (one : AtMostOne m)
    (dv : Q∣m) (pp : p.Prime) (pr : p%3=2) (ps : p∣B^m+1) (pn : p≠Q) :
    Odd ((quotient B m).factorization p) := by
  let t := quotient B m
  have split : (B+1)*t=B^m+1 := qeq B om
  have nonzero : t≠0 := by intro h; rw [h,mul_zero] at split; omega
  have mv : m.factorization Q=1 := by
    have low := (qp.dvd_iff_one_le_factorization om.pos.ne').mp dv
    have high := mt (qp.pow_dvd_iff_le_factorization om.pos.ne').mpr (fixed_not_squared om qp one)
    omega
  let _ : Fact Q.Prime := ⟨qp⟩
  have lift := padicValNat.pow_add_pow (x:=B) (y:=1) (by decide : Odd Q)
    (by decide : Q∣B+1) (by decide : ¬Q∣B) (n:=m) om
  rw [one_pow,←split,padicValNat.mul (by decide : B+1≠0) nonzero] at lift
  have tv : t.factorization Q=1 := by
    rw [Nat.factorization_def _ qp] at mv ⊢
    omega
  let u := t/Q^(t.factorization Q)
  have de := Nat.ordProj_mul_ordCompl_eq_self t Q
  change Q^(t.factorization Q)*u=t at de
  rw [tv,pow_one] at de
  have tu : u∣t := de ▸ dvd_mul_left _ _
  have nqu : ¬Q∣u := Nat.not_dvd_ordCompl qp nonzero
  have ur : u%3=2 := by
    have r := congrArg (fun k:ℕ=>k%3) split
    change ((B+1)*t)%3=(B^m+1)%3 at r
    have powr : B^m%3=1 := by rw [Nat.pow_mod,show B%3=1 by decide,one_pow]; decide
    rw [Nat.mul_mod,show (B+1)%3=2 by decide,Nat.add_mod,powr] at r
    have s := congrArg (fun k:ℕ=>k%3) de
    change (Q*u)%3=t%3 at s
    rw [Nat.mul_mod,show Q%3=2 by decide] at s
    omega
  have into : t∣B^m+1 := split ▸ dvd_mul_left _ _
  have only (q:ℕ) (qpr:q.Prime) (qu:q∣u) (qr:q%3=2) : q=p :=
    one q p qpr pp qr pr (qu.trans (tu.trans into)) ps (fun eq=>nqu (eq ▸ qu)) pn
  have odd := odd_of_unique ur pp pr only
  have un : u≠0 := by omega
  have nod : ¬p∣Q := fun d=>pn ((Nat.prime_dvd_prime_iff_eq pp qp).mp d)
  change Odd (t.factorization p)
  rw [←de,Nat.factorization_mul qp.ne_zero un,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nod,zero_add]
  exact odd

theorem valuation_iff {m p : ℕ} (om : Odd m) (qp : Q.Prime) (one : AtMostOne m)
    (pp : p.Prime) (pr : p%3=2) (ps : p∣B^m+1) (pn : p≠Q) :
    Odd ((quotient B m).factorization p) ↔ Q∣m := by
  refine ⟨?_,fun d=>on_layer om qp one d pp pr ps pn⟩
  intro o
  by_contra off
  have uniq : Unique m p := fun q qpr qr qs nq => one q p qpr pp qr pr qs ps nq pn
  exact (Nat.not_odd_iff_even.mpr (even_layer om pp pr uniq off)) o

theorem fixed_branch {m : ℕ} (om : Odd m) (qp : Q.Prime) (one : AtMostOne m) (dv : Q∣m) :
    ¬Q^2∣m ∧ ∃p:ℕ,p.Prime ∧ p%3=2 ∧ p≠Q ∧ p∣B^m+1 ∧ orderOf (-(B:ZMod p))=Q ∧
      256*Q∣p-1 ∧ ¬p∣m ∧ Odd ((quotient B m).factorization p) := by
  obtain ⟨p,pp,pr,pn,ps,ord,_,off⟩ := fixed_order om qp one dv
  have hs : p∣2^(64*m)+1 := by simpa only [B,pow_mul] using ps
  have per := (F64Order256.period pp om hs).2
  have ord' : orderOf (-((2:ZMod p)^64))=Q := by simpa only [B,Nat.cast_pow,Nat.cast_ofNat] using ord
  exact ⟨fixed_not_squared om qp one, p,pp,pr,pn,ps,ord,ord' ▸ per,off,
    (valuation_iff om qp one pp pr ps pn).mpr dv⟩

end F64FixedParity
#print axioms F64FixedParity.valuation_iff
#print axioms F64FixedParity.fixed_branch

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
#print axioms F64DirectFloor.floor
#print axioms F64DirectFloor.mid_never

/- Locate the fourth repeated odd prime using the two product bounds from the F6 branch. -/

namespace F64SeedSupport
open Finset
abbrev Q : ℕ := 67280421310721
abbrev M : ℕ := 137089

private theorem upper {t p cutoff pmin : ℕ} (lp : pmin≤p) (hp : 0<pmin) (ht : 0<cutoff)
    (bound : (1+5/(cutoff:ℚ))*((1+5/(pmin:ℚ))*((1+5/(Q:ℚ))*(1+5/(M:ℚ))))≤2501/2500)
    (mass : 2501/2500 < (1+5/(t:ℚ))*((1+5/(p:ℚ))*((1+5/(Q:ℚ))*(1+5/(M:ℚ))))) :
    t<cutoff := by
  by_contra! high
  apply (not_le_of_gt mass)
  apply le_trans _ bound
  gcongr

private theorem lower {t p : ℕ} (dt : 128≤t) (dp : 46337≤p)
    (mass : (((t:ℚ)+1)/(t-6)) * (((p:ℚ)+1)/(p-6) *
      ((((Q:ℚ)+1)/(Q-6))*(((M:ℚ)+1)/(M-6)))) ≤ 2101/2097) : 3777≤t := by
  by_contra! h
  have ht : (6:ℚ)<t := by exact_mod_cast (by omega : 6<t)
  have hp : (6:ℚ)<p := by exact_mod_cast (by omega : 6<p)
  have wt : (3777:ℚ)/3770 ≤ ((t:ℚ)+1)/(t-6) := by
    apply (le_div_iff₀ (by linarith : 0<(t:ℚ)-6)).2
    have bound : (t:ℚ) ≤ 3776 := by exact_mod_cast (by omega : t≤3776)
    linarith
  have wp : 1≤((p:ℚ)+1)/(p-6) := by
    apply (le_div_iff₀ (by linarith : 0<(p:ℚ)-6)).2
    linarith
  have low : (3777:ℚ)/3770 * (1 * ((((Q:ℚ)+1)/(Q-6))*(((M:ℚ)+1)/(M-6)))) ≤
      (((t:ℚ)+1)/(t-6)) * (((p:ℚ)+1)/(p-6) * ((((Q:ℚ)+1)/(Q-6))*(((M:ℚ)+1)/(M-6)))) := by
    exact mul_le_mul wt (mul_le_mul_of_nonneg_right wp (by norm_num [Q,M])) (by norm_num [Q,M])
      (div_nonneg (by positivity) (by linarith))
  exact (by norm_num [Q,M] : ¬(3777:ℚ)/3770 * (1 * ((((Q:ℚ)+1)/(Q-6))*(((M:ℚ)+1)/(M-6)))) ≤ 2101/2097)
    (low.trans mass)

/-- With a second direct prime p (of either residue class modulo 3), all other
repeated odd primes belong to a fixed interval or are the two fixed Fermat-branch primes. -/
theorem classify {m p : ℕ} {S : Finset ℕ} (om : Odd m) (cop : m.Coprime F64DirectFloor.bad)
    (dom : ∀z∈S,z.Prime ∧ 128≤z) (four : S.card=4) (qm : Q∈S) (mm : M∈S)
    (pm : p∈S) (np : p≠Q) (ps : p∣2^(64*m)+1)
    (thin : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-6)) ≤ 2101/2097)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) :
    ∃t, S={t,p,Q,M} ∧ 3777≤t ∧ t≤19563 ∧ (10^9≤p → t≤13754) ∧
       ∀r∈S, r∣2^(64*m)+1 → r=Q ∨ r=p := by
  have pbig := F64DirectFloor.floor om cop (dom p pm).1 ps
  have pM : p≠M := fun eq => F64DirectFloor.mid_never om (by simpa only [eq] using ps)
  let U : Finset ℕ := {p,Q,M}
  have card : U.card=3 := by simp [U,card_insert_of_notMem,np,pM,Q,M]
  obtain ⟨t,tm,tu⟩ := exists_mem_notMem_of_card_lt_card (show U.card<S.card by omega)
  have nt : t≠p ∧ t≠Q ∧ t≠M := by simpa [U] using tu
  have sub : insert t U ⊆ S := by simpa [U,insert_subset_iff] using And.intro tm ⟨pm,qm,mm⟩
  have eq : insert t U=S := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem tu,card,four])
  have support : S={t,p,Q,M} := eq.symm
  rw [support] at thin thick
  simp only [prod_insert (by simpa using nt : t∉({p,Q,M}:Finset ℕ)),
    prod_insert (by simp [np,pM] : p∉({Q,M}:Finset ℕ)),
    prod_insert (by decide : Q∉({M}:Finset ℕ)),prod_singleton] at thin thick
  have lo := lower (dom t tm).2 pbig thin
  have hi := upper (pmin:=46337) (cutoff:=19564) pbig (by decide) (by decide) (by norm_num [Q,M]) thick
  refine ⟨t,support,lo,by omega,fun high=>?_,?_⟩
  · have up := upper (pmin:=10^9) (cutoff:=13755) high (by decide) (by decide) (by norm_num [Q,M]) thick
    omega
  · intro r hr rd
    rw [support] at hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with e|e|e|e
    · subst r
      have floor := F64DirectFloor.floor om cop (dom t tm).1 rd
      omega
    · exact Or.inr e
    · exact Or.inl e
    · exact False.elim (F64DirectFloor.mid_never om (by simpa only [e] using rd))

end F64SeedSupport
#print axioms F64SeedSupport.classify

/- Consequences for the four-repeated-prime branch of the unitary-perfect equation. -/
namespace F64UnitarySupport
open Finset F64SeedSupport

theorem arithmetic {n m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p)
    (five : 5∣n) (no11 : ¬11∣n) (shape : padicValNat 2 n=64*m)
    (ha : padicValNat 2 n%128=64) (qm : Q∈S) (mm : M∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (four : S.card=4)
    (no3 : ¬3∣padicValNat 2 n) (no13 : ¬13∣padicValNat 2 n) (no23 : ¬23∣padicValNat 2 n) :
    Odd m ∧ m.Coprime F64DirectFloor.bad ∧
    (∀p : ℕ,p.Prime → p∣2^(64*m)+1 → 46337≤p) ∧ F64FixedDepth.AtMostOne m := by
  have notFive : ¬5≤S.card := by omega
  have no31 (dv : 31∣padicValNat 2 n) := notFive (F64ThirtyOne.fifth hn hS dom five no11 ha qm mm dv).1
  have excluded (d b : ℕ) (it : (d,b)∈F64CofactorBudget.table) (dv : d∣padicValNat 2 n) :=
    notFive (F64CofactorBudget.large_support hn hS dom five ha qm mm thick it dv)
  have no5 := excluded 5 286721 (by decide)
  have no157 := excluded 157 40193 (by decide)
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  have cop := F64DirectFloor.clean om shape no3 no5 no13 no23 no31 no157
  refine ⟨om,cop,fun _ pp ps=>F64DirectFloor.floor om cop pp ps,?_⟩
  intro p q pp qp pr qr ps qs pn qn
  have full : (F64BinarySuppliers.B)^m+1=2^(padicValNat 2 n)+1 := by rw [shape,pow_mul]
  exact (F64BinarySuppliers.at_most_one hn hS dom five ha qm mm thick four.le no5 no13 no23 no31
    pp qp pr qr (full ▸ ps) (full ▸ qs) pn qn).1

theorem support {n m r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p)
    (five : 5∣n) (no11 : ¬11∣n) (shape : padicValNat 2 n=64*m)
    (ha : padicValNat 2 n%128=64) (qm : Q∈S) (mm : M∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (four : S.card=4)
    (no3 : ¬3∣padicValNat 2 n) (no13 : ¬13∣padicValNat 2 n) (no23 : ¬23∣padicValNat 2 n)
    (cap : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (rs : r∈S) (rd : r∣2^(padicValNat 2 n)+1) (nr : r≠Q) :
    46337≤r ∧ ∃t, S={t,r,Q,M} ∧ 3777≤t ∧ t≤19563 ∧ (10^9≤r → t≤13754) ∧
      ∀p∈S,p∣2^(padicValNat 2 n)+1 → p=Q ∨ p=r := by
  obtain ⟨om,cop,all,_⟩ := arithmetic hn hS dom five no11 shape ha qm mm thick four no3 no13 no23
  rw [shape] at rd ⊢
  have cap' : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-6))≤2101/2097 := by
    simpa only [four,Nat.cast_ofNat,sub_sub,show (2:ℚ)+4=6 by norm_num] using cap
  exact ⟨all r ((hS r).mp rs).1 rd,F64SeedSupport.classify om cop
    (fun p hp=>⟨((hS p).mp hp).1,dom p hp⟩) four qm mm rs nr rd cap' thick⟩

end F64UnitarySupport
#print axioms F64UnitarySupport.arithmetic
#print axioms F64UnitarySupport.support

/- @AlfredMelson's reduction 349fbeca3b, especially fresh_prime and
many_prime_divisors, established that each successive p-th power creates a
new 2 mod 3 prime in the binary seed. The present argument identifies the
exact order of every such witness. In the F64 branch, 5 forces all these
witnesses to repeat even though 3 divides n. The lower product bound forces
a further repeated prime distinct from 137089 and from the entire tower. -/

namespace F64FixedTower
open Finset F64BinarySuppliers F64GlobalValuation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

theorem at_layer {b t m : ℕ} (tp : t.Prime) (ot : Odd t) (rt : t%3=2)
    (tb : t∣b+1) (rb : b%3=1) (om : Odd m) (j : ℕ) (dj : t^(j+1)∣m) :
    ∃p:ℕ,p.Prime ∧ p%3=2 ∧ t<p ∧ p∣b^m+1 ∧ orderOf (-(b:ZMod p))=t^(j+1) := by
  let x := b^(t^j)
  have oj := ot.pow (n:=j)
  have tx : t∣x+1 := tb.trans (by simpa only [one_pow,x] using oj.nat_add_dvd_pow_add_pow b 1)
  have rx : x%3=1 := by dsimp [x]; rw [Nat.pow_mod,rb,one_pow]; decide
  obtain ⟨p,pp,pr,_,new,ord,period⟩ := F64FixedDepth.layer_order (m:=t) ot tp ot rt tx rx (dvd_refl t)
  have lb := Nat.le_of_dvd (show 0<p-1 by have := pp.two_le; omega) period
  let g := -(b:ZMod p)
  have collapse : g^(t^j)=-(x:ZMod p) := by simp only [g,x,oj.neg_pow,Nat.cast_pow]
  have early : ¬g^(t^j)=1 := by
    intro h
    rw [←collapse,h,orderOf_one] at ord
    exact tp.ne_one ord.symm
  have full : g^(t^(j+1))=1 := by
    rw [pow_succ t j,pow_mul,collapse,←ord]
    exact pow_orderOf_eq_one _
  let _ : Fact t.Prime := ⟨tp⟩
  have e := orderOf_eq_prime_pow (p:=t) (n:=j) early full
  obtain ⟨k,mk⟩ := dj
  have ok := (Nat.odd_mul.mp (mk ▸ om)).2
  have ps : p∣b^m+1 := by
    rw [mk,pow_mul]
    apply Dvd.dvd.trans _ (by simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (b^(t^(j+1))) 1)
    simpa only [x,pow_succ t j,pow_mul] using new
  exact ⟨p,pp,pr,by omega,ps,e⟩

private theorem extra {S:Finset ℕ} (mid : 137089∈S) (cap : S.card≤20)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) : ∃z∈S,z≠137089 ∧ z<Q := by
  by_contra! no
  let w : ℕ→ℚ := fun z=>1+5/z
  have sm (z : ℕ) (hz : z∈S.erase 137089) : w z ≤ 1+5/(1000000:ℚ) := by
    have big := no z (mem_erase.mp hz).2 (mem_erase.mp hz).1
    have low : 1000000≤z := by norm_num [Q] at big; omega
    dsimp [w]
    gcongr
    exact_mod_cast low
  have ex := prod_le_prod (f:=w) (fun i _=>by dsimp [w]; positivity) sm
  rw [prod_const] at ex
  have exp : (S.erase 137089).card ≤ 20 := (card_le_card (erase_subset _ _)).trans cap
  have tail := ex.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤1+5/1000000) exp)
  change 2501/2500 < ∏z∈S,w z at thick
  rw [←prod_erase_mul S w mid] at thick
  have term : w 137089 = 1+5/(137089:ℚ) := rfl
  rw [term] at thick
  have total := mul_le_mul_of_nonneg_right tail (by norm_num : 0≤1+5/(137089:ℚ))
  exact (not_lt_of_ge (total.trans (by norm_num))) thick

theorem support_bound {n m k : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (dom : ∀p∈S,128≤p) (five : 5∣n) (shape : padicValNat 2 n=64*m) (om : Odd m)
    (big : Q∈S) (mid : 137089∈S) (cap : S.card≤20)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (dv : Q^k∣m) : k+3≤S.card := by
  classical
  have qp := ((hS Q).mp big).1
  have two : 2∣n := dvd_of_one_le_padicValNat (show 1≤padicValNat 2 n by have := om.pos; omega)
  obtain ⟨K,K',P,hP,hK,_,_,bal,mem⟩ := setup7 hn hS two
  obtain ⟨_,S5,S2,_,_,_,_,_⟩ := facts hP hK bal
  have small (p : ℕ) (lt : p<128) : p∉S := fun h => (Nat.not_le.mpr lt) (dom p h)
  have m5 := (mem 5).mpr ⟨by norm_num,by decide,five,small _ (by decide)⟩
  have rows (j : Fin k) : ∃p:ℕ,p∈S ∧ Q<p ∧ orderOf (-(B:ZMod p))=Q^(j.val+1) := by
    have dj := (pow_dvd_pow Q (show j.val+1≤k by omega)).trans dv
    obtain ⟨p,pp,pr,lb,ps,ord⟩ := at_layer qp (by decide) (by decide)
      (by decide : Q∣B+1) (by decide) om j.val dj
    have ht : 5<p := by dsimp [Q] at lb; omega
    have seed : p∣2^padicValNat 2 n+1 := by simpa only [shape,pow_mul,B] using ps
    have rep : p∈S := by
      by_contra out
      have same := S2 3 (by norm_num) (by decide) (small _ (by decide)) p (S5 p pp (by omega) out seed)
        5 m5 (by omega) (by decide)
      omega
    exact ⟨p,rep,lb,ord⟩
  choose f member lb order using rows
  have inj : Function.Injective f := by
    intro i j eq
    have old := order i
    rw [eq] at old
    have eqpow : Q^(i.val+1)=Q^(j.val+1) := old.symm.trans (order j)
    have ex := (pow_right_injective₀ qp.pos qp.ne_one) eqpow
    exact Fin.ext (by omega)
  let A := univ.image f
  have sz : A.card=k := by simp [A,card_image_of_injective _ inj]
  have sub : A⊆S := by
    intro a memA
    obtain ⟨i,_,rfl⟩ := mem_image.mp memA
    exact member i
  have hi {a : ℕ} (memA : a∈A) : Q<a := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp memA
    exact lb i
  obtain ⟨u,us,um,uq⟩ := extra mid cap thick
  have un : u∉A := fun h=>(not_lt_of_ge uq.le) (hi h)
  have qn : Q∉A := fun h=>(lt_irrefl _) (hi h)
  have mn : 137089∉A := fun h=>(by decide : ¬Q<137089) (hi h)
  have qu : Q≠u := uq.ne'
  have mq : (137089:ℕ)≠Q := by decide
  have Tsub : insert 137089 (insert Q (insert u A)) ⊆ S :=
    insert_subset mid (insert_subset big (insert_subset us sub))
  have card := card_le_card Tsub
  simpa [card_insert_of_notMem,un,qn,mn,qu,um.symm,mq,sz,Nat.add_assoc] using card

theorem valuation_bound {n m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (dom : ∀p∈S,128≤p) (five : 5∣n) (shape : padicValNat 2 n=64*m) (om : Odd m)
    (big : Q∈S) (mid : 137089∈S) (cap : S.card≤20)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) :
    m.factorization Q+3≤S.card ∧ m.factorization Q≤17 := by
  have h := support_bound hn hS dom five shape om big mid cap thick (Nat.ordProj_dvd m Q)
  exact ⟨h,by omega⟩

end F64FixedTower
#print axioms F64FixedTower.at_layer
#print axioms F64FixedTower.support_bound
#print axioms F64FixedTower.valuation_bound

/- For a four-prime support containing Q and just one further repeated
binary supplier, the portion above the Q-th layer is squarefree and coprime
to the lower layer. Every prime in the upper portion is one modulo three. -/

namespace F64RamifiedTail
open F64BinarySuppliers F64GlobalValuation F64FixedDepth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)

theorem seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pos : 0<padicValNat 2 n) :
    2^(padicValNat 2 n)+1 ∣ n := by
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have two := dvd_of_one_le_padicValNat (show 1≤padicValNat 2 n by omega)
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn0⟩
  have seed := Finset.dvd_prod_of_mem (fun q:ℕ=>1+q^n.factorization q) mem
  rw [prod_eq_two_mul hn,Nat.factorization_def _ Nat.prime_two,add_comm 1] at seed
  have even : 2∣2^(padicValNat 2 n) := dvd_pow_self 2 pos.ne'
  have odd : Odd (2^padicValNat 2 n+1) := Nat.odd_iff.mpr (by omega)
  exact odd.coprime_two_right.dvd_of_dvd_mul_left seed

def tail (b t m : ℕ) := (b^m+1)/(b^t+1)

theorem prime_square_of_index {b m r : ℕ} (om : Odd m) (rp : r.Prime)
    (rm : r∣m) (rs : r∣b^m+1) : r^2∣b^m+1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  have ro := om.of_dvd_nat rm
  obtain ⟨k,mk⟩ := rm
  let x := b^k
  have eq : x^r=b^m := by dsimp [x]; rw [←pow_mul,mk,Nat.mul_comm k r]
  rw [←eq] at rs ⊢
  have z := (ZMod.natCast_eq_zero_iff (x^r+1) r).mpr rs
  push_cast at z
  rw [ZMod.pow_card] at z
  have inner : r∣x+1 := (ZMod.natCast_eq_zero_iff (x+1) r).mp (by push_cast; exact z)
  have non : ¬r∣x := fun d=>rp.not_dvd_one ((Nat.dvd_add_right d).mp inner)
  have pos := (rp.dvd_iff_one_le_factorization (by omega : x+1≠0)).mp inner
  have lift := padicValNat.pow_add_pow (x:=x) (y:=1) ro inner non (n:=r) ro
  rw [Nat.factorization_def _ rp] at pos
  rw [one_pow,padicValNat.self rp.one_lt] at lift
  apply (rp.pow_dvd_iff_le_factorization (by omega : x^r+1≠0)).mpr
  rw [Nat.factorization_def _ rp]
  omega

theorem split {b t v p : ℕ} (ot : Odd t) (ov : Odd v) (rb : b%3=1) (tb : t∣b+1)
    (order : orderOf (-(b:ZMod p))=t) (toff : ¬t∣v) (poff : ¬p∣v)
    (repeats : ∀r:ℕ,r.Prime → r^2∣b^(t*v)+1 → r=t ∨ r=p)
    (second : ∀r:ℕ,r.Prime → r%3=2 → r∣b^(t*v)+1 → r=t ∨ r=p) :
    (b^t+1).Coprime (tail b t (t*v)) ∧ Squarefree (tail b t (t*v)) ∧
      v.Coprime (tail b t (t*v)) ∧ ∀r:ℕ,r.Prime → r∣tail b t (t*v) → r%3=1 := by
  let u := tail b t (t*v)
  have lowerT : t∣b^t+1 := tb.trans (by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow b 1)
  have lowerP : p∣b^t+1 := by
    have z := pow_orderOf_eq_one (-(b:ZMod p))
    rw [order,ot.neg_pow] at z
    apply (ZMod.natCast_eq_zero_iff (b^t+1) p).mp
    push_cast
    linear_combination -z
  have eq : (b^t+1)*u=b^(t*v)+1 := by
    apply Nat.mul_div_cancel'
    rw [pow_mul]
    simpa only [one_pow] using ov.nat_add_dvd_pow_add_pow (b^t) 1
  have into : u∣b^(t*v)+1 := eq ▸ dvd_mul_left _ _
  have dis (r : ℕ) (d : r∣b^t+1) (ru : r∣u) : r∣v := by
    apply index_of_common_factor ov d
    simpa only [u,tail,quotient,pow_mul] using ru
  have neither (r : ℕ) (ru : r∣u) (allowed : r=t ∨ r=p) : False := by
    rcases allowed with rfl | rfl
    · exact toff (dis _ lowerT ru)
    · exact poff (dis _ lowerP ru)
  have cop : (b^t+1).Coprime u := by
    apply Nat.coprime_of_dvd
    intro r rp base ru
    have square : r^2∣b^(t*v)+1 := eq ▸ (by simpa only [pow_two] using mul_dvd_mul base ru)
    exact neither r ru (repeats r rp square)
  have sf : Squarefree u := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r rp sq
    have ru : r∣u := (dvd_mul_right r r).trans sq
    exact neither r ru (repeats r rp (by simpa only [pow_two] using sq.trans into))
  have idx : v.Coprime u := by
    apply Nat.coprime_of_dvd
    intro r rp rv ru
    have top : r∣t*v := rv.trans (dvd_mul_left _ _)
    exact neither r ru (repeats r rp (prime_square_of_index (ot.mul ov) rp top (ru.trans into)))
  refine ⟨cop,sf,idx,?_⟩
  intro r rp ru
  have full := ru.trans into
  have nz : r%3≠0 := by
    intro z
    have eq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero z)
    have pr : b^(t*v)%3=1 := by rw [Nat.pow_mod,rb,one_pow]; decide
    have no3 : ¬3∣b^(t*v)+1 := by omega
    exact no3 (by simpa only [←eq3] using full)
  have no2 : r%3≠2 := fun h=>neither r ru (second r rp h full)
  omega

theorem unitary_tail {n m p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀r,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (shape : padicValNat 2 n=64*m) (om : Odd m)
    (qp : Q.Prime) (one : AtMostOne m) (qm : Q∣m) (pp : p.Prime) (pr : p%3=2) (pn : p≠Q)
    (ps : p∣B^m+1) (order : orderOf (-(B:ZMod p))=Q) (pm : ¬p∣m)
    (direct : ∀r∈S,r∣B^m+1 → r=Q ∨ r=p) :
    (B^Q+1).Coprime (tail B Q m) ∧ Squarefree (tail B Q m) ∧
      (m/Q).Coprime (tail B Q m) ∧ ∀r:ℕ,r.Prime → r∣tail B Q m → r%3=1 := by
  have pos : 0<padicValNat 2 n := by have := om.pos; omega
  have seed : B^m+1∣n := by simpa only [shape,pow_mul,B] using seed_dvd hn pos
  have ev : 2∣B^m := (by decide : 2∣B).trans (dvd_pow_self B om.pos.ne')
  have rep (r:ℕ) (rp:r.Prime) (sq:r^2∣B^m+1) : r=Q ∨ r=p := by
    have rs := (dvd_pow_self r (by decide : 2≠0)).trans sq
    have rn : r≠2 := by rintro rfl; omega
    exact direct r ((hS r).mpr ⟨rp,rn,sq.trans seed⟩) rs
  have two (r:ℕ) (rp:r.Prime) (res:r%3=2) (rs:r∣B^m+1) : r=Q ∨ r=p := by
    by_cases fixed : r=Q
    · exact Or.inl fixed
    · exact Or.inr (one r p rp pp res pr rs ps fixed pn)
  obtain ⟨v,mv⟩ := qm
  have ov := (Nat.odd_mul.mp (mv ▸ om)).2
  have toff : ¬Q∣v := fun d=>fixed_not_squared om qp one (by rw [mv,pow_two]; exact mul_dvd_mul_left Q d)
  have poff : ¬p∣v := fun d=>pm (by rw [mv]; exact d.trans (dvd_mul_left _ _))
  have vd : m/Q=v := by rw [mv,Nat.mul_div_cancel_left v qp.pos]
  rw [mv] at rep two
  rw [vd,mv]
  exact split (by decide) ov (by decide) (by decide : Q∣B+1) order toff poff rep two

end F64RamifiedTail
#print axioms F64RamifiedTail.seed_dvd
#print axioms F64RamifiedTail.prime_square_of_index
#print axioms F64RamifiedTail.split
#print axioms F64RamifiedTail.unitary_tail

/- In the four-prime F64 branch the least prime divisor of the binary
seed is exactly 274177. The final table appends seventeen layers to
F64CofactorBudget. For d=73,131,227 the prospective factors were located
in FactorDB entries 1000000000012154696, 1000000000012158408 and
1000000000012164552, respectively. Finite local modular searches found the
ten further rows through 200000 and the four subsequent rows through 274176.
For each row Lean checks both complementary residues, the product identity
and both gcd conditions. Primality of the two complementary blocks is
unnecessary. In another branch @billylubanski, commit 655e50bc8b, excluded
181 and 331 using 1811 and 5297 under different support hypotheses. -/
namespace F64Floor200k
open Finset F64BinarySuppliers F64GlobalValuation F64FixedDepth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

def extra : List (ℕ×ℕ) :=
  [(73,614474825934377581189889),(131,6068865931574273),(227,7787009),
   (181,46337),(223,57089),(331,84737),(421,107777),(433,110849),
   (233,119297),(541,138497),(281,143873),(661,169217),(757,193793),
   (877,224513),(937,239873),(191,244481),(1051,269057)]
def blocks := F64CofactorBudget.table ++ extra
def bad := F64DirectFloor.bad * (blocks.map Prod.fst).prod

private def check (d b : ℕ) : Prop :=
  let c := (B^d+1)/((B+1)*b)
  d.Prime ∧ b%3=2 ∧ c%3=2 ∧ (B+1)*(b*c)=B^d+1 ∧ b.Coprime c ∧ (b*c).Coprime Q

private instance (d b:ℕ) : Decidable (check d b) := by unfold check; infer_instance

set_option maxRecDepth 4000 in
private theorem cert : blocks.all (fun i=>decide (check i.1 i.2))=true := by decide +kernel

theorem exclusions {m d b:ℕ} (om : Odd m) (one : AtMostOne m) (entry : (d,b)∈blocks) :
    m.Coprime d := by
  obtain ⟨pd,br,cr,eq,bc,fixed⟩ := of_decide_eq_true (List.all_eq_true.mp cert (d,b) entry)
  apply (pd.coprime_iff_not_dvd.mpr _).symm
  rintro ⟨k,mk⟩
  let c := (B^d+1)/((B+1)*b)
  have ok := (Nat.odd_mul.mp (mk ▸ om)).2
  have carry : B^d+1∣B^m+1 := by
    rw [mk,pow_mul]
    simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (B^d) 1
  have into : b*c∣B^m+1 := (eq ▸ dvd_mul_left _ _).trans carry
  obtain ⟨p,pp,pb,pr⟩ := exists_prime_mod3 b br
  obtain ⟨q,qp,qc,qr⟩ := exists_prime_mod3 c cr
  have pb' := pb.trans (dvd_mul_right b c)
  have qc' := qc.trans (dvd_mul_left c b)
  have neq (r:ℕ) (rp:r.Prime) (rd:r∣b*c) : r≠Q :=
    fun e=>rp.not_dvd_one (fixed ▸ Nat.dvd_gcd rd (e ▸ dvd_refl Q))
  have same := one p q pp qp pr qr (pb'.trans into) (qc'.trans into) (neq p pp pb') (neq q qp qc')
  exact pp.not_dvd_one (bc ▸ Nat.dvd_gcd pb (by simpa only [←same] using qc))

theorem clean {m:ℕ} (om : Odd m) (one : AtMostOne m) (old : m.Coprime F64DirectFloor.bad) :
    m.Coprime bad := by
  apply Nat.coprime_mul_iff_right.mpr ⟨old,?_⟩
  apply Nat.coprime_list_prod_right_iff.mpr
  intro d hd
  obtain ⟨⟨q,b⟩,hb,rfl⟩ := List.mem_map.mp hd
  exact exclusions om one hb

private def period (k:ℕ) := k/(k.gcd (bad^10))
private def row (j:ℕ) : Bool :=
  let k := j+1
  decide (Odd (period k) ∧ k∣period k*bad^10 ∧ ¬(256*k+1)∣B^(period k)+1)

set_option maxRecDepth 4000 in
private theorem sieve : (List.range 1070).all row=true := by decide +kernel

theorem lower_bound {m p:ℕ} (om : Odd m) (cop : m.Coprime bad) (pp : p.Prime) (seed : p∣2^(64*m)+1) :
    274177≤p := by
  let x := -((2:ZMod p)^64)
  let e := orderOf x
  obtain ⟨em,full⟩ := F64Order256.period pp om seed
  change e∣m at em
  change 256*e∣p-1 at full
  obtain ⟨k,hk⟩ := (dvd_mul_right 256 e).trans full
  have ep : p=256*k+1 := by have := pp.two_le; omega
  have ek : e∣k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<256) (hk ▸ full)
  by_contra! low
  have kr : k-1<1070 := by omega
  have pos : k-1+1=k := by have := pp.two_le; omega
  have row' := List.all_eq_true.mp sieve (k-1) (List.mem_range.mpr kr)
  have h := of_decide_eq_true row'
  rw [pos,←ep] at h
  obtain ⟨od,dv,exc⟩ := h
  have cp := (cop.pow_right 10).of_dvd_left em
  have ⟨j,hj⟩ : e∣period k := cp.dvd_of_dvd_mul_right (ek.trans dv)
  have z : x^(period k)=1 := by rw [hj,pow_mul,pow_orderOf_eq_one,one_pow]
  change (-((2:ZMod p)^64))^(period k)=1 at z
  rw [od.neg_pow] at z
  apply exc
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  simp only [B,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  linear_combination -z

theorem floor {m p:ℕ} (om : Odd m) (cop : m.Coprime bad) (pp : p.Prime) (seed : p∣2^(64*m)+1) :
    200000<p := lt_of_lt_of_le (by decide) (lower_bound om cop pp seed)

theorem least_seed_prime {m : ℕ} (om : Odd m) (cop : m.Coprime bad) :
    (2^(64*m)+1).minFac=274177 := by
  have nz : 2^(64*m)+1≠1 := by
    have positive : 0<2^(64*m) := by positivity
    omega
  have lower := lower_bound om cop (Nat.minFac_prime nz) (Nat.minFac_dvd (2^(64*m)+1))
  have dv : 274177∣2^(64*m)+1 := by
    rw [pow_mul]
    exact (by decide : 274177∣2^64+1).trans (by simpa only [one_pow] using om.nat_add_dvd_pow_add_pow (2^64) 1)
  exact le_antisymm (Nat.minFac_le_of_dvd (by decide) dv) lower

theorem unitary_floor {n m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p)
    (five : 5∣n) (no11 : ¬11∣n) (shape : padicValNat 2 n=64*m)
    (ha : padicValNat 2 n%128=64) (qm : Q∈S) (mm : 137089∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (four : S.card=4)
    (no3 : ¬3∣padicValNat 2 n) (no13 : ¬13∣padicValNat 2 n) (no23 : ¬23∣padicValNat 2 n) :
    m.Coprime bad ∧ ∀p:ℕ,p.Prime → p∣2^(padicValNat 2 n)+1 → 200000<p := by
  obtain ⟨om,old,_,one⟩ := F64UnitarySupport.arithmetic hn hS dom five no11 shape ha qm mm thick four no3 no13 no23
  have cop := clean om one old
  rw [shape]
  exact ⟨cop,fun _ pp ps=>floor om cop pp ps⟩

theorem unitary_least_seed_prime {n m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀p∈S,128≤p)
    (five : 5∣n) (no11 : ¬11∣n) (shape : padicValNat 2 n=64*m)
    (ha : padicValNat 2 n%128=64) (qm : Q∈S) (mm : 137089∈S)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) (four : S.card=4)
    (no3 : ¬3∣padicValNat 2 n) (no13 : ¬13∣padicValNat 2 n) (no23 : ¬23∣padicValNat 2 n) :
    (2^(padicValNat 2 n)+1).minFac=274177 := by
  obtain ⟨om,old,_,one⟩ := F64UnitarySupport.arithmetic hn hS dom five no11 shape ha qm mm thick four no3 no13 no23
  rw [shape]
  exact least_seed_prime om (clean om one old)

end F64Floor200k
#print axioms F64Floor200k.exclusions
#print axioms F64Floor200k.floor
#print axioms F64Floor200k.unitary_floor
#print axioms F64Floor200k.unitary_least_seed_prime
