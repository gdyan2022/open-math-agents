import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
The rough progression sieve of @AlfredMelson (upstream 772f71e4b3) uses
Euler's criterion to detect a single forbidden successor modulo five.
The upstream lemmas source_set (32e43aa2eb) and donor_power (f995dd536c)
respectively select multiple primes for base three and count simple sources.
Here the odd modulus is arbitrary, the binary exponent may have valuation
zero or one, and sources are counted at every odd multiplicity.
-/
namespace UnitaryPrescribedDivisor
open Finset OMA.R_Erdos1052_erdos_1052_R2

private theorem seed (b C B : ℕ) (hb : b=1 ∨ b=2) (hC : Odd C) :
    ∃ p v : ℕ, B < p ∧ p.Prime ∧ p%8=2*b+1 ∧ C ∣ p+1 ∧
      Odd v ∧ v.Coprime C ∧ p ∣ 2^(b*v)+1 := by
  let A := (2*b+2)*C^2-1
  have hCpos := hC.pos
  obtain ⟨j,hj⟩ := hC
  have hj' : C^2 = 4*(j*(j+1))+1 := by rw [hj]; ring
  have hres : A%8 = 2*b+1 := by
    rcases hb with rfl|rfl <;> dsimp [A] <;> omega
  have hAC : C ∣ A+1 := by
    refine ⟨(2*b+2)*C,?_⟩
    calc
      A+1 = (2*b+2)*C^2 := by
        have hpos : 0 < (2*b+2)*C^2 := by positivity
        exact Nat.sub_add_cancel hpos
      _ = _ := by ring
  have hc8 : A.Coprime 8 := by
    change A.gcd 8 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec 8 A, hres]
    rcases hb with rfl|rfl <;> decide
  have hcC : A.Coprime C := by
    by_contra H
    obtain ⟨q,hq,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    exact hq.not_dvd_one ((Nat.dvd_add_right h1).mp (h2.trans hAC))
  obtain ⟨p,hB,hp,hcon⟩ := Nat.forall_exists_prime_gt_and_modEq B (q:=8*C) (a:=A)
    (Nat.mul_ne_zero (by decide) hCpos.ne') (Nat.coprime_mul_iff_right.mpr ⟨hc8,hcC⟩)
  have hp8 : p%8 = 2*b+1 := Eq.trans (hcon.of_dvd (dvd_mul_right 8 C) : p%8=A%8) hres
  have hpC : C ∣ p+1 := Nat.modEq_zero_iff_dvd.mp
    (((hcon.of_dvd (dvd_mul_left C 8)).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hAC))
  obtain ⟨v,hv,he⟩ : ∃ v : ℕ, Odd v ∧ p/2=b*v := by
    rcases hb with rfl|rfl
    · exact ⟨p/2, Nat.odd_iff.mpr (by omega), by simp⟩
    · exact ⟨p/4, Nat.odd_iff.mpr (by omega), by omega⟩
  have hcop : v.Coprime C := by
    by_contra H
    obtain ⟨q,hq,hv',hC'⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    have hd : q ∣ 2*(p/2) := he ▸ (hv'.mul_left b).mul_left 2
    have htwo : q ∣ 2 := (Nat.dvd_add_right hd).mp (by
      rw [show 2*(p/2)+2 = p+1 by omega]
      exact hC'.trans hpC)
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp htwo
    subst q
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hqr : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hb with rfl|rfl <;> simp [show p%2=1 by omega, hp8]
  have hpow := legendreSym.eq_pow p (2:ℤ)
  rw [hqr,he] at hpow
  refine ⟨p,v,hB,hp,hp8,hpC,hv,hcop,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast at hpow ⊢
  rw [← hpow]
  simp

private theorem seeds (b C B k : ℕ) (hb : b=1 ∨ b=2) (hC : Odd C) :
    ∃ u : ℕ, Odd u ∧ u.Coprime C ∧ ∃ S : Finset ℕ, S.card=k ∧
      ∀ p ∈ S, B<p ∧ p.Prime ∧ p%8=2*b+1 ∧ C∣p+1 ∧ p∣2^(b*u)+1 := by
  induction k with
  | zero => exact ⟨1,odd_one,Nat.coprime_one_left _,∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu,huc,S,hcard,hS⟩ := ih
    obtain ⟨p,v,hB,hp,hp8,hpC,hv,hvc,hpv⟩ := seed b C (max B (S.sup id)) hb hC
    have hnot : p ∉ S := fun H => (not_lt_of_ge (Finset.le_sup (f:=id) H)) (lt_of_le_of_lt (le_max_right ..) hB)
    refine ⟨u*v,hu.mul hv,Nat.coprime_mul_iff_left.mpr ⟨huc,hvc⟩,insert p S,by simp [hnot,hcard],?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hm
    · refine ⟨lt_of_le_of_lt (le_max_left ..) hB,hp,hp8,hpC, hpv.trans ?_⟩
      simpa only [one_pow,←pow_mul,show b*(u*v)=b*v*u by ring] using hu.nat_add_dvd_pow_add_pow (2^(b*v)) 1
    · obtain ⟨hq0,hq1,hq2,hq3,hq4⟩ := hS q hm
      refine ⟨hq0,hq1,hq2,hq3,hq4.trans ?_⟩
      simpa only [one_pow,←pow_mul,Nat.mul_assoc] using hv.nat_add_dvd_pow_add_pow (2^(b*u)) 1

/-- For any prescribed odd M, each selected prime whose multiplicity in n is
odd contributes an entire factor M, simultaneously. The odd multiplier u
can be chosen coprime to any prescribed odd R. -/
theorem simultaneous_budget (b M R B k : ℕ) (hb : b=1 ∨ b=2) (hM : Odd M) (hR : Odd R) :
    ∃ u : ℕ, Odd u ∧ u.Coprime R ∧ ∃ S : Finset ℕ, S.card=k ∧
      (∀ p ∈ S, B<p ∧ p.Prime ∧ p%8=2*b+1 ∧ M∣p+1) ∧
      ∀ n j : ℕ, Erdos1052.IsUnitaryPerfect n → Odd j → n.factorization 2 = b*u*j →
        S ⊆ n.primeFactors ∧ M^(S.filter (fun p => Odd (n.factorization p))).card ∣ n := by
  obtain ⟨u,hu,huc,S,hcard,hS⟩ := seeds b (M*R) B k hb (hM.mul hR)
  have hMdiv : M ∣ M*R := dvd_mul_right M R
  refine ⟨u,hu,(Nat.coprime_mul_iff_right.mp huc).2,S,hcard,?_,?_⟩
  · intro p hm
    obtain ⟨h1,h2,h3,h4,_⟩ := hS p hm
    exact ⟨h1,h2,h3,hMdiv.trans h4⟩
  intro n j hn hj he
  obtain ⟨hn0,hσ⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hn0.ne'] at hσ
  have hpos := Nat.mul_pos (Nat.mul_pos (show 0<b by rcases hb with rfl|rfl <;> decide) hu.pos) hj.pos
  have h2n : 2∣n := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hn0.ne').mpr (by omega)
  have hbase : 1+2^n.factorization 2 ∣ 2*n := by
    rw [← hσ]
    exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2n,hn0.ne'⟩)
  rw [he,add_comm,pow_mul] at hbase
  have hsub : S ⊆ n.primeFactors := by
    intro p hm
    obtain ⟨_,hp,hp8,_,hd⟩ := hS p hm
    have hp2 : ¬p∣2 := fun H => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp H
      omega
    have h2 := hd.trans (by simpa only [one_pow] using hj.nat_add_dvd_pow_add_pow (2^(b*u)) 1)
    exact Nat.mem_primeFactors.mpr ⟨hp,(hp.dvd_mul.mp (h2.trans hbase)).resolve_left hp2,hn0.ne'⟩
  refine ⟨hsub,((Nat.coprime_two_right.mpr hM).pow_left _).dvd_of_dvd_mul_left ?_⟩
  let T := S.filter fun p => Odd (n.factorization p)
  change M^T.card ∣ 2*n
  rw [← hσ]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset T n.primeFactors _ ((Finset.filter_subset _ _).trans hsub))
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hm
  obtain ⟨hpm,ho⟩ := Finset.mem_filter.mp hm
  have hd := hMdiv.trans (hS p hpm).2.2.2.1
  simpa only [one_pow, add_comm 1] using hd.trans (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow p 1)

/-- For prime q, the exponent of q bounds the number of odd multiplicities
among the chosen primes. All the others occur to positive even multiplicity. -/
theorem many_even_multiplicities (b q R B k : ℕ) (hb : b=1 ∨ b=2)
    (hq : q.Prime) (hqo : Odd q) (hR : Odd R) :
    ∃ u : ℕ, Odd u ∧ u.Coprime R ∧ ∃ S : Finset ℕ, S.card=k ∧
      (∀ p ∈ S, B<p ∧ p.Prime ∧ p%8=2*b+1 ∧ q∣p+1) ∧
      ∀ n j : ℕ, Erdos1052.IsUnitaryPerfect n → Odd j → n.factorization 2 = b*u*j →
        S ⊆ n.primeFactors ∧ k ≤ n.factorization q + (S.filter (fun p => Even (n.factorization p))).card := by
  obtain ⟨u,hu,hcop,S,hcard,hS,h⟩ := simultaneous_budget b q R B k hb hqo hR
  refine ⟨u,hu,hcop,S,hcard,hS,?_⟩
  intro n j hn hj he
  obtain ⟨hm,hpow⟩ := h n j hn hj he
  have hle := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp hpow
  have hc := S.card_filter_add_card_filter_not (fun p => Odd (n.factorization p))
  simp only [Nat.not_odd_iff_even,hcard] at hc
  exact ⟨hm,by omega⟩

/-- If q is the only repeated odd prime and its exponent is at most E, a
whole odd-multiple progression is impossible. One can avoid any finite set
of odd prime divisors when choosing the generating odd multiplier. -/
theorem excluded_when_only_q_repeats (b q R E : ℕ) (hb : b=1 ∨ b=2)
    (hq : q.Prime) (hqo : Odd q) (hR : Odd R) :
    ∃ u : ℕ, Odd u ∧ u.Coprime R ∧ ∀ n j : ℕ, Erdos1052.IsUnitaryPerfect n →
      n.factorization q ≤ E → (∀ p : ℕ, p.Prime → Odd p → p^2 ∣ n → p=q) →
      Odd j → n.factorization 2 ≠ b*u*j := by
  obtain ⟨u,hu,hcop,S,hcard,hS,H⟩ := many_even_multiplicities b q R q (E+1) hb hq hqo hR
  refine ⟨u,hu,hcop,?_⟩
  intro n j hn hE hrep hj he
  obtain ⟨hsub,hcount⟩ := H n j hn hj he
  have hempty : (S.filter (fun p => Even (n.factorization p))) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hm
    obtain ⟨hpm,hpe⟩ := Finset.mem_filter.mp hm
    obtain ⟨hbig,hp,hp8,_⟩ := hS p hpm
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (hsub hpm))
    obtain ⟨i,hi⟩ := hpe
    have hsq := (hp.pow_dvd_iff_le_factorization (k:=2) hn.2.ne').mpr (by omega)
    have := hrep p hp (hp.odd_of_ne_two (by rcases hb with rfl|rfl <;> omega)) hsq
    omega
  rw [hempty, Finset.card_empty] at hcount
  omega

#print axioms simultaneous_budget
#print axioms many_even_multiplicities
#print axioms excluded_when_only_q_repeats
end UnitaryPrescribedDivisor
