import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! For a unitary perfect number with 3 its sole repeated odd prime,
assume that its ternary exponent e is 2 modulo 4. The total multiplicity
of 3 in the successors p+1 of ordinary primes p below each cutoff is at
most 668 (one billion), 779 (2^32), or 798 (five billion), respectively.
The finite certificate rules out composite smooth terminals using just
one proper divisor each. The successor inclusion and uniqueness follow
from @adammcarter's kernel identities and @cole-dexter's #48702; the
normalized ternary charge is due to @defvs and @rodolfoquint's branch. -/


namespace ThreeChainSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
  (kernel_balance_three)

def ordinary (n:ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter fun p => p ∉ ({3}:Finset ℕ)
def HasChild (p:ℕ) := ∃ q : ℕ, q.Prime ∧ 3<q ∧ q ∣ p+1
noncomputable def linked (n:ℕ) : Finset ℕ := by classical exact (ordinary n).filter HasChild
noncomputable def bottom (n:ℕ) := ordinary n \ linked n
theorem smooth_bottom {n p:ℕ} (hp:p∈bottom n) :
    p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3 := by
  classical
  obtain ⟨pm,pn⟩ := mem_sdiff.mp hp
  have no : ¬HasChild p := fun h => pn (mem_filter.mpr ⟨pm,h⟩)
  have sub : (p+1).primeFactors ⊆ ({2,3}:Finset ℕ) := by
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    have qd := Nat.dvd_of_mem_primeFactors hq
    have small : q ≤ 3 := by by_contra! big; exact no ⟨q,qp,big,qd⟩
    have := qp.two_le
    simp only [mem_insert, mem_singleton]
    omega
  calc
    p+1 = ∏ q ∈ (p+1).primeFactors, q^(p+1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ q ∈ ({2,3}:Finset ℕ), q^(p+1).factorization q := by
      apply prod_subset sub
      intro q _ h
      have zero : (p+1).factorization q=0 := by
        simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using h
      simp [zero]
    _ = _ := by simp

end ThreeChainSupport

/- Three-adic charge along the successor chains. A simple prime contributes
its own charge while passing the remaining logarithmic allowance to a smaller
prime. Only the primes with (2,3)-smooth successors survive the sum. -/
namespace ThreeLogForest
open Finset ThreeChainSupport
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1 (kernel_balance_three)

def val (p:ℕ) := (p+1).factorization 3
def room (X p:ℕ) := if p=5 then 0 else Nat.log 3 ((X-1)/(2*(p-1)))
def low (n X:ℕ) := (ordinary n).filter (fun p => p≤X)
noncomputable def leaves (n X:ℕ) := (bottom n).filter (fun p => p≤X)

private theorem growth {p q:ℕ} (pp:p.Prime) (big:3<p) (qp:q.Prime) (qb:3<q)
    (dv:q∣p+1) : 2*(3^val p)*(q-1) ≤ p-1 := by
  have vdvd : 3^val p ∣ p+1 := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have cop : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three qp).mpr (by omega)
  have both := (cop.pow_left (val p)).mul_dvd_of_dvd_of_dvd vdvd dv
  have odd : Odd (3^(val p)*q) := (show Odd (3^val p) from (by decide : Odd (3:ℕ)).pow).mul (qp.odd_of_ne_two (by omega))
  have even : 2∣p+1 := by
    obtain ⟨t,ht⟩ := pp.odd_of_ne_two (by omega)
    exact ⟨t+1,by omega⟩
  have all := odd.coprime_two_left.mul_dvd_of_dvd_of_dvd even both
  have size := Nat.le_of_dvd (by omega : 0<p+1) all
  have power : 0<3^val p := by positivity
  have eq : q-1+1=q := by omega
  have prod := congrArg (fun t => (2*(3^val p))*t) eq
  simp only [Nat.mul_add,Nat.mul_one] at prod
  rw [←Nat.mul_assoc] at size
  omega

private theorem step {p q X:ℕ} (p2:3<p) (q2:3<q) (q5:q≠5) (cap:p≤X)
    (edge:2*(3^val p)*(q-1)≤p-1) : room X p + val p ≤ room X q := by
  have a : 0<p-1 := by omega
  have b : 0<2*(q-1) := by omega
  have d : 0<(X-1)/(p-1) := Nat.div_pos (by omega) a
  have lim : room X p ≤ Nat.log 3 ((X-1)/(p-1)) := by
    unfold room
    split
    · omega
    · exact Nat.log_mono_right (Nat.div_le_div_left (by omega) a)
  have pow := (Nat.pow_le_pow_right (by decide : 0<3) lim).trans (Nat.pow_log_le_self 3 d.ne')
  have bound := (Nat.le_div_iff_mul_le a).mp pow
  rw [show room X q = Nat.log 3 ((X-1)/(2*(q-1))) by simp [room,q5]]
  apply Nat.le_log_of_pow_le (by decide)
  apply (Nat.le_div_iff_mul_le b).mpr
  rw [pow_add]
  calc
    _ = 3^room X p * (2*(3^val p)*(q-1)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ edge).trans bound

theorem concentration {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hs:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (res:n.factorization 3%4=2) (X:ℕ) :
    ∑p∈low n X, val p ≤ ∑p∈leaves n X, (val p+room X p) := by
  classical
  obtain ⟨props,eq⟩ := kernel_balance_three hn hs
  obtain ⟨incl,_,one,_,_,_,_,busy⟩ := facts props (prime_dvd_prime_pow (z:=3) (e:=n.factorization 3) (by decide)) eq
  have fived := (show 5∣1+3^2 by decide).trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (e0:=2) res)
  have five := busy 5 (by decide) (by decide) (by decide) fived
  let S := low n X
  let T := S.filter HasChild
  have sub : T⊆S := filter_subset _ _
  let g (p:ℕ) := if h:HasChild p then h.choose else 0
  have spec {p:ℕ} (h:p∈T) : (g p).Prime ∧ 3<g p ∧ g p∣p+1 := by
    have h' : HasChild p := (mem_filter.mp h).2
    simpa only [g,dif_pos h'] using h'.choose_spec
  have pm {p:ℕ} (h:p∈S) : p∈ordinary n := (mem_filter.mp h).1
  have bound {p:ℕ} (h:p∈S) : p≤X := (mem_filter.mp h).2
  have big {p:ℕ} (h:p∈S) : 3<p := by
    have pp := props p (pm h)
    have sz := pp.1.two_le
    have n3 : p≠3 := by simpa only [mem_singleton] using (mem_filter.mp (pm h)).2
    obtain ⟨_,n2⟩ := pp
    omega
  have edges {p:ℕ} (h:p∈T) := growth (props p (pm (sub h))).1 (big (sub h)) (spec h).1 (spec h).2.1 (spec h).2.2
  have range' : T.image g ⊆ S := by
    intro q h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨prime,qbig,dvd⟩ := spec hp
    apply mem_filter.mpr
    refine ⟨incl _ prime (by omega) (by simp only [mem_singleton]; omega) p (pm (sub hp)) dvd,?_⟩
    have size := edges hp
    have hmin : 1≤2*3^val p := Nat.succ_le_of_lt (by positivity)
    have hq := Nat.mul_le_mul_right (g p-1) hmin
    simp only [one_mul] at hq
    have cap := bound (sub hp)
    omega
  have inj : Set.InjOn g (↑T) := by
    intro p hp s hs' same
    obtain ⟨pr,qb,dv⟩ := spec hp
    exact one _ pr (by omega) (by simp only [mem_singleton]; omega) p (pm (sub hp)) s (pm (sub hs')) dv (same ▸ (spec hs').2.2)
  have move : ∑p∈T,(room X p+val p) ≤ ∑p∈S,room X p := calc
    _ ≤ ∑p∈T,room X (g p) := by
      apply sum_le_sum
      intro p hp
      have q5 : g p≠5 := fun h => five p (pm (sub hp)) (h ▸ (spec hp).2.2)
      exact step (big (sub hp)) (spec hp).2.1 q5 (bound (sub hp)) (edges hp)
    _ = ∑q∈T.image g,room X q := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset range'
  have splitV := sum_sdiff sub (f:=val)
  have splitW := sum_sdiff sub (f:=room X)
  have terms : S \ T = leaves n X := by
    ext p
    simp [S,T,low,leaves,bottom,linked,and_assoc]
    tauto
  rw [sum_add_distrib] at move
  rw [←terms,sum_add_distrib]
  change ∑p∈S,val p ≤ _
  omega

#print axioms concentration
end ThreeLogForest

/- Smooth terminal certificates. Each discarded composite has a checked
proper divisor. All other entries in the rectangle are counted, whether
or not their primality is known. -/
namespace ThreeSmoothCaps
open Finset ThreeChainSupport ThreeLogForest

def cutoff (z:Fin 3) : ℕ := if z=0 then 1000000000 else if z=1 then 4294967296 else 5000000000
def cap (z:Fin 3) : ℕ := if z=0 then 668 else if z=1 then 779 else 798
def box : Finset (ℕ×ℕ) := (range 33) ×ˢ (range 21)
private def factors : Array ℕ :=
  #[0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    0, 0, 0, 0, 7, 5, 31, 0, 0, 5, 7, 19, 0, 5, 1063, 23, 7, 5, 17, 167, 0,
    0, 0, 5, 0, 17, 0, 5, 0, 7, 131, 5, 11, 31, 71, 5, 0, 11, 1019, 5, 23, 0,
    0, 0, 0, 5, 0, 29, 7, 5, 73, 53, 0, 5, 7, 101, 5009, 5, 233, 0, 7, 0, 0,
    3, 0, 11, 0, 5, 13, 107, 11, 5, 0, 7, 13, 5, 0, 13, 59, 5, 11, 0, 0, 0,
    0, 5, 7, 0, 0, 5, 0, 47, 7, 5, 17, 379, 167, 5, 7, 53, 257, 5, 0, 0, 0,
    3, 0, 5, 11, 71, 0, 5, 0, 11, 61, 5, 839, 7, 11, 5, 37, 73, 0, 0, 0, 0,
    0, 0, 0, 5, 7, 19, 23, 5, 439, 0, 7, 5, 31, 0, 17, 5, 0, 0, 0, 0, 0,
    3, 13, 7, 0, 5, 0, 431, 13, 5, 11, 13, 313, 5, 13, 7, 0, 0, 0, 0, 0, 0,
    7, 5, 17, 23, 113, 5, 7, 523, 47, 5, 0, 9239, 7, 5, 23, 0, 0, 0, 0, 0, 0,
    3, 37, 5, 0, 7, 11, 5, 23, 2591, 1933, 5, 1187, 41, 349, 5, 0, 0, 0, 0, 0, 0,
    23, 0, 7, 5, 0, 0, 17, 5, 7, 29, 1823, 5, 601, 19, 0, 0, 0, 0, 0, 0, 0,
    3, 11, 191, 13, 5, 0, 7, 1367, 5, 13, 103, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 5, 0, 29, 7, 5, 137, 0, 23, 5, 7, 12101, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 23, 5, 0, 1151, 37, 5, 11, 7, 59, 5, 7369, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    7, 197, 0, 5, 73, 23, 7, 5, 0, 863, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 421, 13, 11, 5, 13, 31, 131, 5, 23, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 5, 7, 43, 0, 5, 0, 19, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 0, 5, 191, 11, 0, 5, 61, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 71, 79, 5, 7, 53, 17, 5, 5737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 13, 7, 23, 5, 11, 43, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    7, 5, 0, 163, 0, 5, 7, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 11, 5, 71, 7, 251, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    47, 19, 7, 5, 23, 241, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 6563, 11, 13, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    31, 5, 17, 1699, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 1223, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    7, 47, 137, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 15683, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    233, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 431, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def base (a:ℕ×ℕ) : ℕ := 2^a.1*3^a.2-1
private def term (X:ℕ) (a:ℕ×ℕ) : ℕ :=
  let p := base a
  let d := factors[21*a.1+a.2]?.getD 0
  if 3<p ∧ p≤X ∧ ¬(1<d ∧ d<p ∧ d∣p) then a.2+room X p else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem totals (z:Fin 3) : ∑a∈box,term (cutoff z) a = cap z := by
  fin_cases z <;> decide +kernel

private def code (p:ℕ) : ℕ×ℕ := ((p+1).factorization 2, (p+1).factorization 3)

theorem certified {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hs:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (res:n.factorization 3%4=2) (z:Fin 3) :
    ∑p∈low n (cutoff z),val p ≤ cap z := by
  let X := cutoff z
  let L := leaves n X
  have lim : X≤5000000000 := by fin_cases z <;> decide
  have boundsP {p:ℕ} (h:p∈L) : p∈bottom n ∧ p≤X := mem_filter.mp h
  have smooth {p:ℕ} (h:p∈L) : p+1 = 2^(code p).1 * 3^(code p).2 :=
    smooth_bottom (boundsP h).1
  have value {p:ℕ} (h:p∈L) : base (code p) = p := by
    unfold base
    rw [←smooth h]; omega
  have prime {p:ℕ} (h:p∈L) : p.Prime := Nat.prime_of_mem_primeFactors
    (mem_erase.mp (mem_filter.mp (mem_sdiff.mp (boundsP h).1).1).1).2
  have largeP {p:ℕ} (h:p∈L) : 3<p := by
    have pp := (prime h).two_le
    have op := (mem_sdiff.mp (boundsP h).1).1
    have two := (mem_erase.mp (mem_filter.mp op).1).1
    have three : p≠3 := by simpa only [mem_singleton] using (mem_filter.mp op).2
    omega
  have inside : L.image code ⊆ box := by
    intro a ha
    obtain ⟨p,h,rfl⟩ := mem_image.mp ha
    have eq := smooth h
    have px := (boundsP h).2
    apply mem_product.mpr
    constructor <;> apply mem_range.mpr
    · by_contra! big
      have low := Nat.pow_le_pow_right (by decide : 0<2) big
      have pos : 0<3^(code p).2 := by positivity
      have upper := Nat.le_mul_of_pos_right (2^(code p).1) pos
      norm_num at low
      omega
    · by_contra! big
      have low := Nat.pow_le_pow_right (by decide : 0<3) big
      have pos : 0<2^(code p).1 := by positivity
      have upper := Nat.le_mul_of_pos_left (3^(code p).2) pos
      norm_num at low
      omega
  have inj : Set.InjOn code (↑L) := by
    intro p hp q hq eq
    exact (value hp).symm.trans ((congrArg base eq).trans (value hq))
  have mass (p:ℕ) (hp:p∈L) : val p+room X p = term X (code p) := by
    let d := factors[21*(code p).1+(code p).2]?.getD 0
    have no : ¬(1<d ∧ d<p ∧ d∣p) := by
      rintro ⟨big,small,dvd⟩
      rcases (Nat.dvd_prime (prime hp)).mp dvd with h|h <;> omega
    dsimp only [term]
    rw [value hp,if_pos ⟨largeP hp,(boundsP hp).2,no⟩]
    rfl
  calc
    _ ≤ ∑p∈L,(val p+room X p) := concentration hn hs res X
    _ = ∑a∈L.image code,term X a := by rw [sum_image inj]; exact sum_congr rfl mass
    _ ≤ ∑a∈box,term X a := sum_le_sum_of_subset inside
    _ = _ := totals z

#print axioms certified
end ThreeSmoothCaps

namespace ThreeSmoothCaps
open Finset ThreeLogForest ThreeChainSupport
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1 (kernel_balance_three)

def above (n X:ℕ) := (ordinary n).filter (fun p => X<p)

theorem split_cap {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hs:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (res:n.factorization 3%4=2) (z:Fin 3) :
    n.factorization 3 ≤ (2^padicValNat 2 n+1).factorization 3 + cap z +
        ∑p∈above n (cutoff z),val p := by
  obtain ⟨ps,eq⟩ := kernel_balance_three hn hs
  have props (p) (hp:p∈ordinary n) : p.Prime ∧ p≠2 ∧ p≠3 :=
    ⟨(ps p hp).1,(ps p hp).2,by simpa only [mem_singleton] using (mem_filter.mp hp).2⟩
  have full := Erdos1052OddThreeBudget.normalized_three_charge props eq
  change n.factorization 3 = _ + ∑p∈ordinary n,val p at full
  have parts := Finset.sum_filter_add_sum_filter_not (ordinary n) (fun p => p≤cutoff z) val
  simp only [not_le] at parts
  have h := certified hn hs res z
  change ∑p∈low n (cutoff z),val p + ∑p∈above n (cutoff z),val p = _ at parts
  omega

private theorem even_seed {a:ℕ} (even:Even a) : (2^a+1).factorization 3 = 0 := by
  obtain ⟨b,hb⟩ := even
  have eq : 2^a = 4^b := by rw [hb,show b+b=2*b by omega,pow_mul]; rfl
  have m : 4^b%3=1 := by rw [Nat.pow_mod,show 4%3=1 by decide,one_pow]; decide
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [eq,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,m]
  decide

private theorem seed_cap {a:ℕ} (mod18:a%18≠9) :
    (2^a+1).factorization 3 ≤ 2 := by
  by_cases ho : Odd a
  · rw [Erdos1052OddThreeArithmetic.seed_factorization_three ho]
    have low : a.factorization 3 < 2 := by
      by_contra! high
      have dvd := (Nat.prime_three.pow_dvd_iff_le_factorization ho.pos.ne').mpr high
      have dm : 9 ∣ a := by norm_num at dvd ⊢; exact dvd
      have od := Nat.odd_iff.mp ho
      omega
    omega
  · rw [even_seed (Nat.not_odd_iff_even.mp ho)]
    decide
def guaranteed (z:Fin 3) : ℕ := if z=0 then 132 else if z=1 then 21 else 2

theorem beyond {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hs:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (res:n.factorization 3%4=2)
    (large:800<n.factorization 3) (mod18:padicValNat 2 n%18≠9) (z:Fin 3) :
    guaranteed z ≤ ∑p∈above n (cutoff z),val p := by
  have h := split_cap hn hs res z
  have seed := seed_cap mod18
  fin_cases z <;> norm_num [guaranteed,cap] at h ⊢ <;> omega

theorem even_beyond {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hs:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (res:n.factorization 3%4=2)
    (large:800<n.factorization 3) (even:Even (padicValNat 2 n)) (z:Fin 3) :
    guaranteed z + 2 ≤ ∑p∈above n (cutoff z),val p := by
  have h := split_cap hn hs res z
  rw [even_seed even] at h
  fin_cases z <;> norm_num [guaranteed,cap] at h ⊢ <;> omega

theorem has_large_prime {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hs:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (res:n.factorization 3%4=2)
    (large:800<n.factorization 3) (mod18:padicValNat 2 n%18≠9) :
    ∃p∈n.primeFactors, 5000000000<p ∧ 3∣p+1 := by
  have h := beyond hn hs res large mod18 (2:Fin 3)
  change 2 ≤ ∑p∈above n 5000000000,val p at h
  by_contra! no
  have zero : ∑p∈above n 5000000000,val p = 0 := by
    apply sum_eq_zero
    intro p hp
    obtain ⟨mem,lim⟩ := mem_filter.mp hp
    have inN := (mem_erase.mp (mem_filter.mp mem).1).2
    exact Nat.factorization_eq_zero_of_not_dvd (no p inN lim)
  omega

#print axioms beyond
#print axioms even_beyond
#print axioms has_large_prime
end ThreeSmoothCaps
