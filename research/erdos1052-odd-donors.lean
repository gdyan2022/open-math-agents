import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
# Odd-exponent prime divisors linked by the unitary product

Suppose `n` is unitary-perfect and `3 ∤ n`. The mod-three component argument
of @cbastean (upstream commit 235b2c36a5) gives an odd-exponent prime
`q ≡ 7 (mod 12)`. We show that each prime divisor `q ≡ 3 (mod 4)` must
have a distinct odd-exponent prime `p` with `q ∣ 1+p^{v_p(n)}`. In the
three-free case the donor is odd and `p ≡ 1 (mod 3)`. This applies to the
connected endpoint, so the odd part of `n` has at least two distinct primes
of odd exponent. The argument uses no hypothesis involving 5 or a lower bound
on `v₂(n)`. Quadratic reciprocity prevents two primes equal to three modulo
four from supplying one another. If the first donor equals seven modulo
twelve, it requires a third, distinct odd-exponent prime.

The unitary product and the classical modulo-three constraints appear in
M. V. Subbarao and L. J. Warren, *Unitary perfect numbers*, Canadian
Mathematical Bulletin 9 (1966), Lemmas 1–2, doi:10.4153/CMB-1966-018-4.
Earlier upstream reciprocity arguments for a first power in one direction
include @Acelogic (806eada8fc, `reciprocal_mod_four`) and @Pixelstorm44
(5d244d8e88, `no_core_source`). Here both shifts have arbitrary exponents.
-/

namespace UnitaryOddDonors

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
  (connected_source endpoint_shape)

/-- A prime equal to two modulo three must occur to an even exponent. -/
lemma even_residue_two {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (hp : p ∈ n.primeFactors) (hm : p%3=2) : Even (n.factorization p) := by
  apply Nat.not_odd_iff_even.mp
  intro ho
  have hz : (p : ZMod 3) = -1 := by
    calc
      _ = ((p%3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
      _ = -1 := by rw [hm]; decide
  have hd : 3 ∣ 1+p^n.factorization p := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hz,ho.neg_one_pow,add_neg_cancel]
  have hprod : 1+p^n.factorization p ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  exact h3 ((Nat.prime_three.dvd_mul.mp (hd.trans hprod)).resolve_left (by decide))

/-- No prime `3 mod 4` can be supplied by a source of even exponent. -/
theorem odd_donor {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hm : q%4=3) :
    ∃ p ∈ n.primeFactors, p ≠ q ∧ Odd (n.factorization p) ∧ q ∣ 1+p^n.factorization p := by
  have qr := Nat.prime_of_mem_primeFactors hq
  have qn := Nat.dvd_of_mem_primeFactors hq
  have hprod : q ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right qn _
  obtain ⟨p,hp,hd⟩ := (qr.prime.dvd_finsetProd_iff _).mp hprod
  have hpq : p≠q := by
    rintro rfl
    have hex := Nat.Prime.factorization_pos_of_dvd qr hn.2.ne' qn
    exact qr.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p (by omega : n.factorization p≠0))).mp hd)
  have ho : Odd (n.factorization p) := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    let : Fact q.Prime := ⟨qr⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    have hsq : ((p : ZMod q)^k)^2 = -1 := by
      rw [← pow_mul,show k*2=n.factorization p by omega]
      exact eq_neg_of_add_eq_zero_right hz
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq) hm
  exact ⟨p,hp,hpq,ho,hd⟩

/-- The connected endpoint has a distinct odd-exponent donor. -/
theorem linked_odd_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n) :
    ∃ q ∈ n.primeFactors, ∃ p ∈ n.primeFactors, q≠2 ∧ p≠2 ∧ p≠q ∧
      Odd (n.factorization q) ∧ Odd (n.factorization p) ∧
      q%12=7 ∧ q%16≠7 ∧ 19≤q ∧ Even ((1+q^n.factorization q).factorization 2) ∧ p%3=1 ∧ q ∣ 1+p^n.factorization p := by
  have he (p : ℕ) (hp : p ∈ n.primeFactors) (hm : p%3=2) : n.factorization p%2=0 :=
    Nat.even_iff.mp (even_residue_two hn h3 hp hm)
  obtain ⟨q,hq,hq2,_,hv⟩ := connected_source hn h3 he
  obtain ⟨hqo,h12,h16,h19⟩ := endpoint_shape h3 hq hq2 he hv
  obtain ⟨p,hp,hpq,hpo,hd⟩ := odd_donor hn hq (by omega)
  have hnot : p%3≠2 := fun hm => (Nat.not_even_iff_odd.mpr hpo) (even_residue_two hn h3 hp hm)
  have hzero : p%3≠0 := fun hm => h3 ((Nat.dvd_of_mod_eq_zero hm).trans (Nat.dvd_of_mem_primeFactors hp))
  exact ⟨q,hq,p,hp,hq2,by omega,hpq,hqo,hpo,h12,h16,h19,hv,by omega,hd⟩


/-- Two distinct primes `3 mod 4` cannot both divide a shifted power of the other. -/
theorem no_mutual_donation {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4=3) (hq4 : q%4=3) (hpq : p≠q)
    (hd : p ∣ 1+q^i) : ¬q ∣ 1+p^j := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have nonsquare {a b e : ℕ} [Fact a.Prime] (ha : a%4=3) (hdiv : a ∣ 1+b^e) :
      ¬IsSquare (b : ZMod a) := by
    intro hs
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at hz
    have hneg : (b : ZMod a)^e = -1 := eq_neg_of_add_eq_zero_right hz
    have hsquare := hs.pow e
    rw [hneg] at hsquare
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsquare) ha
  intro hd'
  exact nonsquare hp4 hd ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp4 hq4 hpq).mpr
    (nonsquare hq4 hd'))

/-- An odd-exponent donor for the connected endpoint either equals one modulo
12 or requires a third, distinct odd-exponent donor. Thus if exactly two odd
primes have odd exponent they occupy the classes 7 and 1 modulo 12. -/
theorem donor_chain {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n) :
    ∃ q ∈ n.primeFactors, ∃ p ∈ n.primeFactors, q≠2 ∧ p≠2 ∧ p≠q ∧
      Odd (n.factorization q) ∧ Odd (n.factorization p) ∧
      q%12=7 ∧ q%16≠7 ∧ 19≤q ∧ Even ((1+q^n.factorization q).factorization 2) ∧ p%3=1 ∧ q ∣ 1+p^n.factorization p ∧
      (p%12=1 ∨ ∃ r ∈ n.primeFactors, r≠2 ∧ r≠q ∧ r≠p ∧ Odd (n.factorization r) ∧
        r%3=1 ∧ p ∣ 1+r^n.factorization r) := by
  obtain ⟨q,hq,p,hp,hq2,hp2,hpq,hqo,hpo,hq12,hq16,h19,hv,hp3,hd⟩ := linked_odd_exponents hn h3
  refine ⟨q,hq,p,hp,hq2,hp2,hpq,hqo,hpo,hq12,hq16,h19,hv,hp3,hd,?_⟩
  by_cases hgood : p%12=1
  · exact Or.inl hgood
  have hpodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2)
  have hp4 : p%4=3 := by omega
  obtain ⟨r,hr,hrp,hro,hd'⟩ := odd_donor hn hp hp4
  have hrq : r≠q := by
    rintro rfl
    exact no_mutual_donation (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hr)
      hp4 (by omega) hpq hd' hd
  have hnot : r%3≠2 := fun hm => (Nat.not_even_iff_odd.mpr hro) (even_residue_two hn h3 hr hm)
  have hzero : r%3≠0 := fun hm => h3 ((Nat.dvd_of_mod_eq_zero hm).trans (Nat.dvd_of_mem_primeFactors hr))
  exact Or.inr ⟨r,hr,by omega,hrq,hrp,hro,by omega,hd'⟩

end UnitaryOddDonors
