import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# A quartic character constraint for unitary-perfect numbers

Let n be unitary-perfect, 2 ∣ n, 5 ∤ n, and 4 ∣ v₂(n). For each prime
divisor q, put e(q) = v_q(n), x(q) = q^e(q), and f(q) = 1 + x(q).
Use the discrete logarithm L to base 2 on the nonzero classes modulo 5,
with values in ℤ/4ℤ. For odd p ∣ n the contribution of q at p is

  L(p) · (v_p(f(q)) − [p=q]e(q)).

Join two sources when both have nonzero contributions at the same odd p.
Let C be the component of 2. The exact unitary product equation makes
every column sum zero; this remains true after restriction to C.
Evaluating L on the shifts yields the following congruence:

  ∑_{q ∈ C, q ≠ 2} ((x(q) mod 5) − v₂(f(q))) ≡ 3 mod 4.

Only odd-exponent primes can contribute. Either a source contributes 3,
or sources contribute both 1 and 2, or at least three sources contribute
1. These alternatives are made disjoint in `signature_alternatives`.
When 3 ∤ n also, any individual charge-three source below 103 must be
q = 7 with e(q) ≡ 1 mod 4. This is a necessary condition on a hypothetical
unitary-perfect number. The bound on a = v₂(n) asked by H3 remains open.

The unitary-divisor product identity is imported from the upstream R1
formalization. See M. V. Subbarao and L. J. Warren, Unitary perfect numbers,
Canadian Mathematical Bulletin 9 (1966), https://doi.org/10.4153/CMB-1966-018-4.
The earlier mod-3 component argument is by @cbastean (upstream commit
235b2c36a5, theorem connected_source); the mod-5 construction here uses
order-four residues and includes each source's own denominator valuation.
-/

namespace UnitaryFive
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self prod_eq_two_mul)

def logFive (x : ℕ) : ZMod 4 :=
  if x%5=2 then 1 else if x%5=3 then 3 else if x%5=4 then 2 else 0

@[simp] lemma logFive_one : logFive 1 = 0 := by decide
@[simp] lemma logFive_two : logFive 2 = 1 := by decide

lemma logFive_mul {x y : ℕ} (hx : ¬ 5 ∣ x) (hy : ¬ 5 ∣ y) :
    logFive (x*y) = logFive x + logFive y := by
  have Lx := Nat.mod_lt x (by decide : 0 < 5)
  have Ly := Nat.mod_lt y (by decide : 0 < 5)
  have X : x % 5 ≠ 0 := fun h => hx (Nat.dvd_of_mod_eq_zero h)
  have Y : y % 5 ≠ 0 := fun h => hy (Nat.dvd_of_mod_eq_zero h)
  unfold logFive
  rw [Nat.mul_mod]
  interval_cases x % 5 <;> interval_cases y % 5 <;> first | contradiction | decide

lemma logFive_pow {x : ℕ} (hx : ¬ 5 ∣ x) (e : ℕ) :
    logFive (x^e) = (e : ZMod 4) * logFive x := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, logFive_mul (fun h => hx ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)) hx,ih]
    push_cast; ring

lemma logFive_prod (D : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ D, ¬ 5 ∣ f p) :
    logFive (∏ p ∈ D, f p) = ∑ p ∈ D, logFive (f p) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
    have old (q : ℕ) (hq : q ∈ D) := h q (Finset.mem_insert_of_mem hq)
    have hprod : ¬ 5 ∣ ∏ q ∈ D, f q := by
      intro h5
      obtain ⟨q,hq,hq5⟩ := ((by decide : Nat.Prime 5).prime.dvd_finsetProd_iff f).mp h5
      exact old q hq hq5
    rw [Finset.prod_insert hp,Finset.sum_insert hp,logFive_mul (h p (Finset.mem_insert_self ..)) hprod,ih old]

lemma logFive_factorization {x : ℕ} {D : Finset ℕ} (hx : 0 < x) (h5 : ¬ 5 ∣ x)
    (hcover : x.primeFactors ⊆ D) :
    logFive x = ∑ p ∈ D, ((x.factorization p : ℕ) : ZMod 4) * logFive p := by
  have local_sum : logFive x = ∑ p ∈ x.primeFactors, ((x.factorization p : ℕ) : ZMod 4)*logFive p := by
    calc
      logFive x = logFive (∏ p ∈ x.primeFactors, p^x.factorization p) :=
        congrArg logFive (prod_primeFactors_pow_self hx.ne').symm
      _ = ∑ p ∈ x.primeFactors, logFive (p^x.factorization p) := logFive_prod _ _ fun p hp hd =>
        h5 (((by decide : Nat.Prime 5).dvd_of_dvd_pow hd).trans (Nat.dvd_of_mem_primeFactors hp))
      _ = _ := Finset.sum_congr rfl (fun p hp =>
        logFive_pow (fun hd => h5 (hd.trans (Nat.dvd_of_mem_primeFactors hp))) _)
  exact local_sum.trans (Finset.sum_subset hcover (fun p _ hnot => by
    have he : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [he]))

def Shares (D Z : Finset ℕ) (A : ℕ → ℕ → ZMod 4) (x y : ℕ) : Prop :=
  x ∈ D ∧ y ∈ D ∧ ∃ p ∈ Z, A x p ≠ 0 ∧ A y p ≠ 0

/-- Sum of local charges on a component of a table with zero column sums. -/
lemma component_conservation (D Z : Finset ℕ) (A : ℕ → ℕ → ZMod 4) (s : ℕ)
    (hcol : ∀ p ∈ Z, ∑ x ∈ D, A x p = 0) :
    ∑ x ∈ D.filter (Relation.ReflTransGen (Shares D Z A) s), (∑ p ∈ Z, A x p) = 0 := by
  classical
  let reach := Relation.ReflTransGen (Shares D Z A) s
  let T := D.filter reach
  change ∑ x ∈ T, (∑ p ∈ Z, A x p) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  by_cases h : ∃ x ∈ T, A x p ≠ 0
  · obtain ⟨x,hx,hxp⟩ := h
    have outside : ∑ y ∈ D.filter (fun y => ¬ reach y), A y p = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      obtain ⟨hyD,hnreach⟩ := Finset.mem_filter.mp hy
      by_contra hny
      obtain ⟨hxD,hrx⟩ := Finset.mem_filter.mp hx
      exact hnreach (hrx.tail ⟨hxD,hyD,p,hp,hxp,hny⟩)
    have hall := hcol p hp
    rw [← Finset.sum_filter_add_sum_filter_not D reach (A · p),outside,add_zero] at hall
    exact hall
  · exact Finset.sum_eq_zero fun x hx => not_not.mp (fun hn => h ⟨x,hx,hn⟩)

end UnitaryFive

namespace UnitaryFive
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def shift (n q : ℕ) := 1 + q ^ n.factorization q

def weight (n q p : ℕ) : ZMod 4 :=
  ((shift n q).factorization p : ZMod 4) * logFive p -
    if p=q then (n.factorization q : ZMod 4) * logFive p else 0

noncomputable def seedComponent (n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter
    (Relation.ReflTransGen (Shares n.primeFactors (n.primeFactors.erase 2) (weight n)) 2)

def charge (n q : ℕ) : ZMod 4 :=
  (if q=2 then logFive (shift n 2) else (((q ^ n.factorization q)%5 : ℕ) : ZMod 4)) -
    ((shift n q).factorization 2 : ZMod 4)

private lemma shift_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    shift n p ∣ 2*n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hp

private lemma shift_covered {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (hp : p ∈ n.primeFactors) :
    (shift n p).primeFactors ⊆ n.primeFactors := by
  intro q hq
  obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  rcases hpp.dvd_mul.mp (hd.trans (shift_dvd hn hp)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h ▸ h2
  · exact Nat.mem_primeFactors.mpr ⟨hpp,h,hn.2.ne'⟩

private lemma log_mass {x : ℕ} (hx : ¬ 5 ∣ x) (hy : ¬ 5 ∣ 1+x) :
    logFive (1+x) - logFive x = ((x%5 : ℕ) : ZMod 4) := by
  have h : (1+x)%5 = (1+x%5)%5 := by omega
  have h0 : x%5 ≠ 0 := by omega
  have h4 : x%5 ≠ 4 := by omega
  have hl := Nat.mod_lt x (by decide : 0<5)
  unfold logFive
  rw [h]
  interval_cases x%5 <;> first | contradiction | decide

private lemma row_sum {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h5 : ¬ 5 ∣ n)
    (h2 : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors) :
    ∑ p ∈ n.primeFactors.erase 2, weight n q p = charge n q := by
  have hm : ¬ 5 ∣ shift n q := fun h => h5
    (((by decide : Nat.Prime 5).dvd_mul.mp (h.trans (shift_dvd hn hq))).resolve_left (by decide))
  have hq5 : ¬ 5 ∣ q := fun hd => h5 (hd.trans (Nat.dvd_of_mem_primeFactors hq))
  have hall := logFive_factorization (show 0 < shift n q by unfold shift; omega) hm (shift_covered hn h2 hq)
  rw [← Finset.add_sum_erase _ _ h2] at hall
  simp only [logFive_two,mul_one] at hall
  unfold weight charge
  rw [Finset.sum_sub_distrib]
  by_cases he : q=2
  · subst q; simpa using (eq_sub_iff_add_eq.mpr (by linear_combination -hall) :
      ∑ p ∈ n.primeFactors.erase 2, ((shift n 2).factorization p : ZMod 4)*logFive p =
        logFive (shift n 2) - ((shift n 2).factorization 2 : ZMod 4))
  · have hmem : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨he,hq⟩
    simp only [Finset.sum_ite_eq',hmem,if_true,he,if_false]
    have hp := logFive_pow hq5 (n.factorization q)
    have hl := log_mass (fun hd => hq5 ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)) hm
    change logFive (shift n q) - logFive (q ^ n.factorization q) = _ at hl
    linear_combination -hall + hl + hp

private lemma column_sum {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors.erase 2) :
    ∑ q ∈ n.primeFactors, weight n q p = 0 := by
  obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
  have hv := congrArg (fun k : ℕ => k.factorization p) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun q hq => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hne), Nat.zero_add] at hv
  have hZ : (∑ q ∈ n.primeFactors, ((shift n q).factorization p : ZMod 4)) =
      (n.factorization p : ZMod 4) := by
    simpa only [Nat.cast_sum,shift] using congrArg (fun j : ℕ => (j : ZMod 4)) hv
  unfold weight
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hZ]
  simp [hp]

/-- The odd sources in the binary source's component carry total charge
three modulo four, whenever five is absent and the binary exponent is a
multiple of four. -/
theorem quartic_seed_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (h5 : ¬ 5 ∣ n) (ha : 4 ∣ n.factorization 2) :
    ∑ q ∈ (seedComponent n).erase 2, charge n q = 3 := by
  classical
  have hc := component_conservation n.primeFactors (n.primeFactors.erase 2) (weight n) 2
    (fun _ hp => column_sum hn hp)
  change ∑ q ∈ seedComponent n, (∑ p ∈ n.primeFactors.erase 2, weight n q p) = 0 at hc
  have rows : ∑ q ∈ seedComponent n, (∑ p ∈ n.primeFactors.erase 2, weight n q p) =
      ∑ q ∈ seedComponent n, charge n q := by
    apply Finset.sum_congr rfl
    intro q hq
    exact row_sum hn h5 h2 (Finset.mem_filter.mp hq).1
  rw [rows] at hc
  have hseed : 2 ∈ seedComponent n := Finset.mem_filter.mpr ⟨h2,.refl⟩
  obtain ⟨k,hk⟩ := ha
  have hmod : 2^(n.factorization 2) ≡ 1 [MOD 5] := by
    rw [hk,pow_mul]
    simpa using (show 2^4 ≡ 1 [MOD 5] by decide).pow k
  have hshift : shift n 2 % 5=2 := by
    change 2^n.factorization 2 % 5 = 1 at hmod
    unfold shift; omega
  have hex := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h2)
  have not2 : ¬ 2 ∣ shift n 2 := by
    have := dvd_pow_self 2 hex.ne'
    unfold shift; omega
  have hcharge : charge n 2 = 1 := by simp [charge,logFive,hshift,Nat.factorization_eq_zero_of_not_dvd not2]
  rw [← Finset.add_sum_erase _ _ hseed,hcharge] at hc
  have h3 : (3 : ZMod 4) = -1 := by decide
  rw [h3]
  linear_combination hc

end UnitaryFive

namespace UnitaryFive

/-- Even exponents carry no quartic charge in the absence of five. -/
theorem even_exponent_zero {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : ¬5 ∣ n) (hq : q ∈ n.primeFactors) (hne : q ≠ 2)
    (he : Even (n.factorization q)) : charge n q = 0 := by
  have hm : ¬5 ∣ shift n q := fun h => h5
    (((by decide : Nat.Prime 5).dvd_mul.mp (h.trans (shift_dvd hn hq))).resolve_left (by decide))
  have hq5 : ¬5 ∣ q := fun hd => h5 (hd.trans (Nat.dvd_of_mem_primeFactors hq))
  obtain ⟨k,hk⟩ := he
  have hodd := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hne
  have hbase4 := Nat.odd_iff.mp (hodd.pow (n := k))
  have hbase5 : q^k % 5 ≠ 0 := fun h => hq5
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  have hs4 : q^n.factorization q % 4 = 1 := by
    have hh : q^k % 4 = 1 ∨ q^k % 4 = 3 := by omega
    rw [hk,pow_add,Nat.mul_mod]; rcases hh with hh|hh <;> rw [hh]
  have hs5 : q^n.factorization q % 5 = 1 := by
    have h4 : q^n.factorization q % 5 ≠ 4 := by unfold shift at hm; omega
    have hl := Nat.mod_lt (q^k) (by decide : 0 < 5)
    rw [hk,pow_add,Nat.mul_mod] at h4 ⊢
    interval_cases q^k % 5 <;> first | decide | contradiction
  have hv : (shift n q).factorization 2 = 1 := by
    have hd : 2 ∣ shift n q := by unfold shift; omega
    have hnot : ¬ 4 ∣ shift n q := by unfold shift; omega
    have hm0 : shift n q ≠ 0 := by unfold shift; omega
    have hl := Nat.prime_two.factorization_pos_of_dvd hm0 hd
    have hu : ¬ 2 ≤ (shift n q).factorization 2 := fun h => hnot ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h)
    omega
  simp [charge,hne,hs5,hv]

/-- Three disjoint alternatives for the local signatures in the binary
component. In the third case at least three distinct sources are required. -/
theorem signature_alternatives {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (h5 : ¬5 ∣ n) (ha : 4 ∣ n.factorization 2) :
    let T := (seedComponent n).erase 2
    (∃ q ∈ T, charge n q=3) ∨
      ((¬∃ q ∈ T, charge n q=3) ∧ (∃ q ∈ T, charge n q=1) ∧ (∃ q ∈ T, charge n q=2)) ∨
      ((¬∃ q ∈ T, charge n q=3) ∧ (¬∃ q ∈ T, charge n q=2) ∧
        3 ≤ (T.filter (fun q => charge n q=1)).card) := by
  classical
  intro T
  have hs : ∑ q ∈ T, charge n q = 3 := quartic_seed_balance hn h2 h5 ha
  by_cases three : ∃ q ∈ T, charge n q=3
  · exact Or.inl three
  right
  by_cases two : ∃ q ∈ T, charge n q=2
  · left; refine ⟨three,?_,two⟩
    by_contra none
    have hzero : (2 : ZMod 4) * (∑ q ∈ T, charge n q) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro q hq
      exact (show ∀ x : ZMod 4, x ≠ 1 → x ≠ 3 → 2*x=0 by decide) _
        (fun hh => none ⟨q,hq,hh⟩) (fun hh => three ⟨q,hq,hh⟩)
    rw [hs] at hzero
    exact (by decide : (2 : ZMod 4)*3 ≠ 0) hzero
  · right; refine ⟨three,two,?_⟩
    have hcount : ∑ q ∈ T, charge n q = ((T.filter (fun q => charge n q=1)).card : ZMod 4) := by
      calc
        _ = ∑ q ∈ T, (if charge n q=1 then (1 : ZMod 4) else 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          exact (show ∀ x : ZMod 4, x≠2 → x≠3 → x=(if x=1 then 1 else 0) by decide) _
            (fun h => two ⟨q,hq,h⟩) (fun h => three ⟨q,hq,h⟩)
        _ = _ := by simp
    have hz := (ZMod.natCast_eq_natCast_iff' _ 3 4).mp (hcount.symm.trans hs)
    omega

end UnitaryFive

namespace UnitaryFive

/-- Raising an odd base to an odd exponent does not change the binary
valuation of its successor. -/
theorem odd_shift_valuation {q e : ℕ} (hq : Odd q) (he : Odd e) :
    (1+q^e).factorization 2 = (1+q).factorization 2 := by
  obtain ⟨r,hr⟩ := hq
  have factor (k : ℕ) : ∃ u : ℕ, Odd u ∧ 1+q^(2*k+1) = (1+q)*u := by
    induction k with
    | zero => exact ⟨1,by decide,by simp⟩
    | succ k ih =>
      obtain ⟨u,hu,hh⟩ := ih
      refine ⟨u+2*r*q^(2*k+1),hu.add_even ⟨r*q^(2*k+1),by ring⟩,?_⟩
      rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
      calc
        _ = (1+q^(2*k+1)) + (1+q)*(2*r)*q^(2*k+1) := by rw [hr]; ring
        _ = _ := by rw [hh]; ring
  obtain ⟨k,rfl⟩ := he
  obtain ⟨u,hu,hh⟩ := factor k
  rw [hh,Nat.factorization_mul (by omega) hu.pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat,add_zero]

/-- A nonzero row in the original 3,5-free branch is an odd-exponent
source congruent to one modulo three; its local charge can be read directly
from the base and its exponent modulo four. -/
theorem active_source {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (h5 : ¬5 ∣ n) (hq : q ∈ n.primeFactors) (hne : q ≠ 2) (hactive : charge n q ≠ 0) :
    Odd (n.factorization q) ∧ q%3=1 ∧ q%5≠4 ∧
      charge n q = (((q^(n.factorization q % 4))%5 : ℕ) : ZMod 4) - ((1+q).factorization 2 : ZMod 4) := by
  have he : Odd (n.factorization q) := Nat.not_even_iff_odd.mp
    (fun h => hactive (even_exponent_zero hn h5 hq hne h))
  have no_shift {p : ℕ} (pp : p.Prime) (p2 : ¬ p ∣ 2) (hpn : ¬p ∣ n) : ¬p ∣ shift n q := fun h =>
    hpn ((pp.dvd_mul.mp (h.trans (shift_dvd hn hq))).resolve_left p2)
  have residue (p : ℕ) (pp : p.Prime) (p2 : ¬p ∣ 2) (hpn : ¬p ∣ n) : q%p ≠ p-1 := by
    intro hh
    apply no_shift pp p2 hpn
    change p ∣ 1+q^n.factorization q
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    have hp1 : ((p-1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub pp.one_le,Nat.cast_one,ZMod.natCast_self,zero_sub]
    have hq' : (q : ZMod p) = -1 := by
      apply Eq.trans _ hp1
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
      rw [hh,Nat.mod_eq_of_lt (by have := pp.pos; omega : p-1<p)]
    rw [hq',he.neg_one_pow,add_neg_cancel]
  have h30 : q%3 ≠ 0 := fun hz => h3 ((Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_of_mem_primeFactors hq))
  have h32 := residue 3 (by decide) (by decide) h3
  have h54 := residue 5 (by decide) (by decide) h5
  have hqzero : ¬5 ∣ q := fun d => h5 (d.trans (Nat.dvd_of_mem_primeFactors hq))
  have powmod : q^n.factorization q ≡ q^(n.factorization q%4) [MOD 5] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    have hunit : (q : ZMod 5) ≠ 0 := fun h => hqzero ((ZMod.natCast_eq_zero_iff q 5).mp h)
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h4 : (q : ZMod 5)^4 = 1 := ZMod.pow_card_sub_one_eq_one hunit
    conv_lhs => rw [← Nat.mod_add_div (n.factorization q) 4,pow_add,pow_mul,h4,one_pow,mul_one]
  refine ⟨he,by omega,h54,?_⟩
  simp only [charge,hne,if_false,shift,odd_shift_valuation ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hne) he]
  rw [show q^n.factorization q%5 = q^(n.factorization q%4)%5 from powmod]

end UnitaryFive

namespace UnitaryFive

set_option synthInstance.maxSize 2048 in
/-- Below 103 the only possible charge-three odd prime is seven, and its
exponent must be one modulo four. -/
theorem small_three {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (h5 : ¬5 ∣ n) (hq : q ∈ n.primeFactors) (hne : q ≠ 2) (hl : q < 103)
    (hc : charge n q = 3) : q=7 ∧ n.factorization q % 4 = 1 := by
  have hnz : charge n q ≠ 0 := fun h => (by decide : (3:ZMod 4) ≠ 0) (hc.symm.trans h)
  obtain ⟨he,hm3,hm5,hx⟩ := active_source hn h3 h5 hq hne hnz
  let j := (1+q).factorization 2
  have hpos : 1+q ≠ 0 := by omega
  have hj : j < 7 := by
    by_contra! h
    have hdiv : 128 ∣ 1+q := (Nat.prime_two.pow_dvd_iff_le_factorization hpos).mpr h
    have := Nat.le_of_dvd (by omega : 0<1+q) hdiv
    omega
  have hd : 2^j ∣ 1+q := (Nat.prime_two.pow_dvd_iff_le_factorization hpos).mpr le_rfl
  have hnd : ¬2^(j+1) ∣ 1+q := fun h =>
    (Nat.not_succ_le_self _) ((Nat.prime_two.pow_dvd_iff_le_factorization hpos).mp h)
  have cert : ∀ p : Fin 103, ∀ d : Fin 4, ∀ v : Fin 7, p.val.Prime → p.val%3=1 → p.val%5≠4 →
      Odd d.val → 2^v.val ∣ 1+p.val → ¬2^(v.val+1) ∣ 1+p.val →
      (((p.val^d.val%5 : ℕ) : ZMod 4) - (v.val : ZMod 4))=3 →
      p.val=7 ∧ d.val=1 := by decide
  have hodd : Odd (n.factorization q % 4) := by
    rw [Nat.odd_iff] at he ⊢
    omega
  exact cert ⟨q,hl⟩ ⟨n.factorization q % 4,Nat.mod_lt _ (by decide)⟩ ⟨j,hj⟩
    (Nat.prime_of_mem_primeFactors hq) hm3 hm5 hodd hd hnd (hx.symm.trans hc)

/-- When one single odd prime accounts for the component's entire nonzero
quartic charge, it is either the exceptional seven or at least 103. -/
theorem isolated_source {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (h5 : ¬5 ∣ n) (h2 : 2 ∈ n.primeFactors) (ha : 4 ∣ n.factorization 2)
    (hq : q ∈ (seedComponent n).erase 2)
    (hisol : ∀ r ∈ (seedComponent n).erase 2, r ≠ q → charge n r=0) :
    (q=7 ∧ n.factorization q%4=1) ∨ 103 ≤ q := by
  classical
  have hs := quartic_seed_balance hn h2 h5 ha
  have hone := Finset.sum_eq_single_of_mem q hq hisol
  have hc : charge n q = 3 := hone.symm.trans hs
  by_cases hlarge : 103 ≤ q
  · exact Or.inr hlarge
  obtain ⟨hne,hqc⟩ := Finset.mem_erase.mp hq
  exact Or.inl (small_three hn h3 h5 (Finset.mem_filter.mp hqc).1 hne (by omega) hc)

end UnitaryFive

namespace UnitaryFive

/-- Direct specialization to the residue class in the assigned H3. -/
theorem residue_sixteen_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : ¬ 5 ∣ n) (h16 : padicValNat 2 n % 24 = 16) :
    ∑ q ∈ (seedComponent n).erase 2, charge n q = 3 := by
  have hfac := Nat.factorization_def n Nat.prime_two
  have hv : 1 ≤ n.factorization 2 := by omega
  have hd : 2 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr hv
  exact quartic_seed_balance hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn.2.ne'⟩) h5 (by omega)

end UnitaryFive
