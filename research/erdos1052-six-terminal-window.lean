import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H2_R1
import Mathlib

/-! The rational table, strengthened endpoint ranks, and the forest estimates in
  FourLeaves come from @futurum-dev, PR #56699, frozen commit
  dd326fcab7355ee010571d25540e34671ff2d2cc, building on DPS0340 (#43665)
  and @adammcarter. We reuse their table verbatim. The lower bound fifteen and
  finite zeta product are from the independent review of the 8600 W proof.
  The new head estimate works for any number of exceptional leaves, and we
  fill the head before bounding the remaining product. When the exponent of 3
  is six, a fifth leaf still leaves enough slack in the product bound to force
  a sixth terminal. The rational bound after five leaves is below 1.965. -/
/- Rational unitary weights and their bounds, from @adammcarter, upstream fafe4f1786. -/
namespace UnitaryFactorWeights
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem weight_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ∏ q ∈ n.primeFactors.erase 2, (1 + 1 / (q : ℚ) ^ n.factorization q) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have hpos : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (hpos p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE, hN, mul_div_assoc, div_self hn', mul_one]
  rwa [← Finset.mul_prod_erase _ _ h2pf] at key

theorem factor_le_one {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) :
    1 + 1 / (q : ℚ) ^ e ≤ 1 + 1 / (q : ℚ) := by
  have h1 : (q : ℚ) ≤ (q : ℚ) ^ e := by
    have : q ≤ q ^ e := Nat.le_self_pow (by omega) q
    exact_mod_cast this
  have h0 : (0 : ℚ) < q := by exact_mod_cast hq
  have := one_div_le_one_div_of_le h0 h1
  linarith

theorem factor_le_two {q e : ℕ} (hq : 1 ≤ q) (he : 2 ≤ e) :
    1 + 1 / (q : ℚ) ^ e ≤ 1 + 1 / (q : ℚ) ^ 2 := by
  have h1 : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ e := by
    have : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    exact_mod_cast this
  have h0 : (0 : ℚ) < (q : ℚ) ^ 2 := pow_pos (by exact_mod_cast hq) 2
  have := one_div_le_one_div_of_le h0 h1
  linarith

-- Section 2. Products of 1 + 1/u^2 over u = 5 mod 6.


end UnitaryFactorWeights

namespace UnitaryBinaryMinimum
open Finset UnitaryFactorWeights
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

private def rate : ℚ := 55/54
private def correction (p : ℕ) : ℚ :=
  if p.Prime ∧ 5≤p ∧ p<55 then
    max 1 (max ((1+1/(p:ℚ))/rate^((1+p).factorization 2)) ((1+1/(p:ℚ)^2)/rate))
  else 1

private theorem correction_ge (p : ℕ) : 1 ≤ correction p := by
  unfold correction
  split <;> simp

private lemma cost_pos {p e : ℕ} (hp : Odd p) :
    1 ≤ (1+p^e).factorization 2 := by
  exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (even_iff_two_dvd.mp (odd_one.add_odd hp.pow))

private lemma weight_by_cost {p e : ℕ} (hp : p.Prime) (hp5 : 5≤p) (he : 1≤e) :
    1+1/(p:ℚ)^e ≤ rate^((1+p^e).factorization 2)*correction p := by
  have hρ : 1 ≤ rate := by norm_num [rate]
  have hρp : 0 < rate := by norm_num [rate]
  have hcost := cost_pos (e:=e) (hp.odd_of_ne_two (by omega))
  have hge : rate ≤ rate^((1+p^e).factorization 2) := by
    simpa only [pow_one] using pow_le_pow_right₀ hρ hcost
  by_cases hsmall : p < 55
  · rw [correction, if_pos ⟨hp,hp5,hsmall⟩]
    by_cases h1 : e=1
    · subst e
      simp only [pow_one]
      have hm := (le_max_left ((1+1/(p:ℚ))/rate^((1+p).factorization 2)) ((1+1/(p:ℚ)^2)/rate)).trans (le_max_right 1 _)
      exact (div_le_iff₀' (pow_pos hρp _)).mp hm
    · have hm := (le_max_right ((1+1/(p:ℚ))/rate^((1+p).factorization 2)) ((1+1/(p:ℚ)^2)/rate)).trans (le_max_right 1 _)
      have hmul := (div_le_iff₀' hρp).mp hm
      exact (UnitaryFactorWeights.factor_le_two hp.pos (by omega)).trans
        (hmul.trans (mul_le_mul_of_nonneg_right hge (le_trans (by norm_num) (le_max_left 1 _))))
  · rw [correction, if_neg (by aesop),mul_one]
    have hl : (54:ℚ) ≤ p := by exact_mod_cast (show 54≤p by omega)
    have ht := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<54) hl
    exact (factor_le_one hp.pos he).trans ((show 1+1/(p:ℚ) ≤ rate by unfold rate; linarith).trans hge)

theorem fifteen_le_binary_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 6 ≤ n.factorization 3) : 15 ≤ n.factorization 2 := by
  classical
  let a := n.factorization 2
  let O := n.primeFactors.erase 2
  let T := O.erase 3
  let cost := fun p : ℕ => (1+p^n.factorization p).factorization 2
  let w := fun p : ℕ => 1+1/(p:ℚ)^n.factorization p
  have h3n : 3∣n := by simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (k:=1) hn.2.ne').mpr (by omega)
  have hmem3 : 3 ∈ O := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn.2.ne'⟩⟩
  have htotal : ∑ p ∈ n.primeFactors, cost p = a+1 := by
    have HH := congrArg (fun x : ℕ => x.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod_apply (by intros; positivity),Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply,Nat.Prime.factorization_self Nat.prime_two] at HH
    simpa only [a,cost,add_comm 1] using HH
  have hsum : ∑ p ∈ T, cost p ≤ a := by
    have hi : ∑ p ∈ O, cost p ≤ ∑ p ∈ n.primeFactors, cost p :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset ..)
    rw [htotal,←Finset.add_sum_erase _ _ hmem3] at hi
    have hpos : 1≤cost 3 := cost_pos (by decide)
    dsimp only [T]
    omega
  have hbound : ∏ p ∈ T, w p ≤ rate^(∑ p ∈ T, cost p)*∏ p ∈ T, correction p := by
    rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => by dsimp [w]; positivity)
    intro p hp
    obtain ⟨hne3,hO⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne2,hm⟩ := Finset.mem_erase.mp hO
    have hprime := Nat.prime_of_mem_primeFactors hm
    have hp3 : p ≠ 3 := hne3
    obtain ⟨j,hj⟩ := hprime.odd_of_ne_two hne2
    have := hprime.two_le
    exact weight_by_cost hprime (by omega) (fact_pos hm)
  have hcorr : ∏ p ∈ T, correction p ≤ ∏ p ∈ Finset.range 55, correction p := by
    calc
      _ = ∏ p ∈ T.filter (fun p => p<55), correction p := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p hp hnot
        have h55 : ¬p<55 := fun h => hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
        simp [correction,h55]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        (fun p _ => (by norm_num : (0:ℚ)≤1).trans (correction_ge p)) (fun p _ _ => correction_ge p)
  have h3w : w 3 ≤ 1+1/(3:ℚ)^6 := by dsimp [w]; gcongr; norm_num
  have heq := weight_eq hn
  change (1+1/(2:ℚ)^a)*(∏ p∈O,w p) = 2 at heq
  rw [←Finset.mul_prod_erase _ _ hmem3] at heq
  have hnon : 0 ≤ ∏ p∈T, w p := Finset.prod_nonneg (fun _ _ => by dsimp [w]; positivity)
  have hab : 2≤a := by
    have ha := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
    by_contra! low
    have ha1 : a=1 := by change 0<a at ha; omega
    have hc : T.card≤1 := by
      have h := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
      rw [Finset.filter_ne',←Nat.factorization_def n Nat.prime_two] at h
      change O.card≤a+1 at h
      dsimp only [T]
      rw [Finset.card_erase_of_mem hmem3]
      omega
    have hb : ∏ p∈T, w p ≤ ∏ _p∈T, (6/5:ℚ) := by
      apply Finset.prod_le_prod (fun _ _ => by dsimp [w]; positivity)
      intro p hp
      obtain ⟨h3',ho⟩ := Finset.mem_erase.mp hp
      obtain ⟨h2',hm⟩ := Finset.mem_erase.mp ho
      have pp := Nat.prime_of_mem_primeFactors hm
      obtain ⟨j,hj⟩ := pp.odd_of_ne_two h2'
      have hne : p≠3 := h3'
      have := pp.two_le
      have hp5 : (5:ℚ)≤p := by exact_mod_cast (show 5≤p by omega)
      have hh := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<5) hp5
      exact (factor_le_one pp.pos (fact_pos hm)).trans (by linarith)
    rw [Finset.prod_const] at hb
    have htail := hb.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 6/5) hc)
    have H := mul_le_mul_of_nonneg_left (mul_le_mul h3w htail hnon (by positivity))
      (by positivity : 0≤1+1/(2:ℚ)^a)
    have H' := heq.symm.trans_le H
    rw [ha1] at H'
    norm_num at H'
  by_contra! hl
  have h14 : a ≤ 14 := by omega
  have hfixed : (∏ p ∈ Finset.range 55, correction p) ≤ 77009/50000 := by decide +kernel
  have htail := hbound.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num [rate] : 1≤rate) hsum)
    (hcorr.trans hfixed) (Finset.prod_nonneg (fun p _ => (by norm_num : (0:ℚ)≤1).trans (correction_ge p)))
    (pow_nonneg (by norm_num [rate]) _))
  have hupper := mul_le_mul_of_nonneg_left (mul_le_mul h3w htail hnon (by positivity))
    (by positivity : 0≤1+1/(2:ℚ)^a)
  have hnum : ∀ i∈Finset.Icc 2 14, (1+1/(2:ℚ)^i)*((1+1/(3:ℚ)^6)*(rate^i*(77009/50000))) < 2 := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> norm_num [rate]
  exact (hnum a (Finset.mem_Icc.mpr ⟨hab,h14⟩)).not_ge (heq.symm.trans_le hupper)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src cop2)

theorem eighteen_when_seven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 7) : 18 ≤ n.factorization 2 := by
  classical
  let a := n.factorization 2
  have ha : 15 ≤ a := fifteen_le_binary_exponent hn (by omega)
  by_contra! low
  change a < 18 at low
  let q : ℕ := if a=15 then 331 else if a=16 then 65537 else 43691
  have qa : q.Prime ∧ 5 ≤ q ∧ q ≠ 547 ∧ q ∣ 1+2^a := by
    dsimp only [q]
    interval_cases a <;> norm_num
  let O := n.primeFactors.erase 2
  let V := O.erase 3
  let J := V.erase 547
  let T := J.erase q
  let cost := fun p : ℕ => (1+p^n.factorization p).factorization 2
  let w := fun p : ℕ => 1+1/(p:ℚ)^n.factorization p
  have src {x y : ℕ} (hp : x.Prime) (h2 : x≠2) (hy : y∈n.primeFactors)
      (hd : x∣1+y^n.factorization y) : x∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,(cop2 hp h2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hy hd),hn.2.ne'⟩
  have p2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have p3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn.2.ne'⟩
  have p547 : 547∈n.primeFactors := src (by norm_num) (by decide) p3 (by rw [h3]; norm_num)
  have pq : q∈n.primeFactors := src qa.1 (by have := qa.2.1; omega) p2 qa.2.2.2
  have m3 : 3∈O := Finset.mem_erase.mpr ⟨by decide,p3⟩
  have m547 : 547∈V := Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,p547⟩⟩
  have mq : q∈J := Finset.mem_erase.mpr ⟨qa.2.2.1,Finset.mem_erase.mpr ⟨by have := qa.2.1; omega,
      Finset.mem_erase.mpr ⟨by have := qa.2.1; omega,pq⟩⟩⟩
  have subset : T ⊆ V := Finset.Subset.trans (Finset.erase_subset ..) (Finset.erase_subset ..)
  have htotal : ∑ p ∈ n.primeFactors, cost p = a+1 := by
    have HH := congrArg (fun x : ℕ => x.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod_apply (by intros; positivity),Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply,Nat.Prime.factorization_self Nat.prime_two] at HH
    simpa only [a,cost,add_comm 1] using HH
  have hsum : ∑ p ∈ T, cost p ≤ a-3 := by
    have hi : ∑ p ∈ O, cost p ≤ ∑ p ∈ n.primeFactors, cost p :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset ..)
    rw [htotal,←Finset.add_sum_erase _ _ m3] at hi
    change cost 3 + ∑ p∈V,cost p ≤ a+1 at hi
    rw [←Finset.add_sum_erase _ _ m547] at hi
    change cost 3 + (cost 547 + ∑ p∈J,cost p) ≤ a+1 at hi
    rw [←Finset.add_sum_erase _ _ mq] at hi
    have c3 : 2 ≤ cost 3 := by
      dsimp only [cost]; rw [h3]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
    have c547 : 1 ≤ cost 547 := cost_pos (by decide)
    have cq : 1 ≤ cost q := cost_pos (qa.1.odd_of_ne_two (by have := qa.2.1; omega))
    dsimp only [T]
    omega
  have hbound : ∏ p ∈ T, w p ≤ rate^(∑ p ∈ T, cost p)*∏ p ∈ T, correction p := by
    rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => by dsimp [w]; positivity)
    intro p hp
    obtain ⟨hne3,hO⟩ := Finset.mem_erase.mp (subset hp)
    obtain ⟨hne2,hm⟩ := Finset.mem_erase.mp hO
    have hprime := Nat.prime_of_mem_primeFactors hm
    have hp3 : p ≠ 3 := hne3
    obtain ⟨j,hj⟩ := hprime.odd_of_ne_two hne2
    have := hprime.two_le
    exact weight_by_cost hprime (by omega) (fact_pos hm)
  have hcorr : ∏ p ∈ T, correction p ≤ ∏ p ∈ Finset.range 55, correction p := by
    calc
      _ = ∏ p ∈ T.filter (fun p => p<55), correction p := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p hp hnot
        have h55 : ¬p<55 := fun h => hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
        simp [correction,h55]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        (fun p _ => (by norm_num : (0:ℚ)≤1).trans (correction_ge p)) (fun p _ _ => correction_ge p)
  have hfixed : (∏ p ∈ Finset.range 55, correction p) ≤ 77009/50000 := by decide +kernel
  have htail := hbound.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num [rate] : 1≤rate) hsum)
    (hcorr.trans hfixed) (Finset.prod_nonneg (fun p _ => (by norm_num : (0:ℚ)≤1).trans (correction_ge p)))
    (pow_nonneg (by norm_num [rate]) _))
  have w547 : w 547 ≤ 1+1/(547:ℚ) := factor_le_one (by decide) (fact_pos p547)
  have wq : w q ≤ 1+1/(q:ℚ) := factor_le_one qa.1.pos (fact_pos pq)
  have eq := weight_eq hn
  change (1+1/(2:ℚ)^a)*(∏ p∈O,w p) = 2 at eq
  rw [←Finset.mul_prod_erase _ _ m3] at eq
  change (1+1/(2:ℚ)^a)*(w 3*∏ p∈V,w p)=2 at eq
  rw [←Finset.mul_prod_erase _ _ m547] at eq
  change (1+1/(2:ℚ)^a)*(w 3*(w 547*∏ p∈J,w p))=2 at eq
  rw [←Finset.mul_prod_erase _ _ mq] at eq
  have w3 : w 3 = 1+1/(3:ℚ)^7 := by dsimp only [w]; rw [h3]; norm_num
  rw [w3] at eq
  have nz (p : ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  have lb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul w547 (mul_le_mul wq htail (Finset.prod_nonneg fun p _ => nz p) (by positivity))
      (mul_nonneg (nz q) (Finset.prod_nonneg fun p _ => nz p)) (by positivity))
    (by positivity : (0:ℚ) ≤ 1+1/3^7)) (by positivity : (0:ℚ) ≤ 1+1/2^a)
  have strict : (1+1/(2:ℚ)^a)*((1+1/(3:ℚ)^7)*((1+1/(547:ℚ))*((1+1/(q:ℚ))*(rate^(a-3)*(77009/50000))))) < 2 := by
    dsimp only [q]
    interval_cases a <;> decide +kernel
  exact strict.not_ge (eq.symm.trans_le lb)

end UnitaryBinaryMinimum

/- Each finite prime product is bounded by the quotient of the Euler products
for zeta at 2 and 4. Removing 2 and 3 gives an upper bound of 54/(5π²). -/

namespace PrimeSquareZeta
open Finset Filter Nat

private lemma full (P : Finset Nat.Primes) :
    (∏ p ∈ P, (1+1/(p:ℝ)^2)) ≤ 15/Real.pi^2 := by
  have h2 := riemannZeta_eulerProduct_hasProd (s:=(2:ℂ)) (by norm_num)
  have h4 := riemannZeta_eulerProduct_hasProd (s:=(4:ℂ)) (by norm_num)
  rw [riemannZeta_two] at h2
  rw [riemannZeta_four] at h4
  have pi0 : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht := h2.div₀ h4 (div_ne_zero (pow_ne_zero 4 pi0) (by norm_num))
  have funEq : (fun x : Nat.Primes => (1-(x:ℂ)^(-(2:ℂ)))⁻¹ / (1-(x:ℂ)^(-(4:ℂ)))⁻¹) =
      (fun x : Nat.Primes => ((1+1/(x:ℝ)^2 : ℝ):ℂ)) := by
    funext p
    have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have hp2 : (p:ℂ)^2 ≠ 1 := by exact_mod_cast (ne_of_gt (one_lt_pow₀ p.prop.one_lt (by decide : 2 ≠ 0)))
    have hsub : (p:ℂ)^2 - 1 ≠ 0 := sub_ne_zero.mpr hp2
    push_cast
    rw [Complex.cpow_neg, Complex.cpow_neg]
    norm_num
    field_simp
    ring
  have valEq : ((Real.pi:ℂ)^2/6)/((Real.pi:ℂ)^4/90) = ((15/Real.pi^2:ℝ):ℂ) := by
    push_cast
    field_simp
    ring
  rw [funEq,valEq] at ht
  have hr : HasProd (fun p : Nat.Primes => (1+1/(p:ℝ)^2)) (15/Real.pi^2) := by
    have nen (p : Nat.Primes) : 0 ≤ (1+1/(p:ℝ)^2) := by positivity
    have f (p : Nat.Primes) : ‖((1+1/(p:ℝ)^2:ℝ):ℂ)‖ = 1+1/(p:ℝ)^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nen p)]
    have val : ‖((15/Real.pi^2:ℝ):ℂ)‖ = 15/Real.pi^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    simpa only [f,val] using ht.norm
  apply ge_of_tendsto hr
  filter_upwards [eventually_ge_atTop P] with T hT
  exact Finset.prod_le_prod_of_subset_of_one_le hT (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))

theorem finite_prime_square_product (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p ∧ 5 ≤ p) :
    ∏ p ∈ U,(1+1/(p:ℚ)^2) ≤ 109427/100000 := by
  classical
  let T := insert 2 (insert 3 U)
  have hall : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · decide
    rcases Finset.mem_insert.mp hp with rfl|hp
    · decide
    exact (hu _ hp).1
  have hh : (∏ p ∈ T, (1+1/(p:ℝ)^2)) ≤ 15/Real.pi^2 := by
    calc
      _ = ∏ p ∈ T.subtype Nat.Prime, (1+1/((p.val:ℕ):ℝ)^2) :=
        (Finset.prod_subtype_of_mem (fun p : ℕ => 1+1/(p:ℝ)^2) hall).symm
      _ ≤ _ := full _
  have n2 : 2 ∉ U := fun h => by have := (hu 2 h).2; omega
  have n3 : 3 ∉ U := fun h => by have := (hu 3 h).2; omega
  simp [T, Finset.prod_insert, n2, n3] at hh
  have hpi := Real.pi_gt_d6
  have pp : (3.141592:ℝ)^2 < Real.pi^2 := by nlinarith [sq_nonneg (Real.pi - 3.141592)]
  have hz : 15/Real.pi^2 ≤ (109427/100000:ℝ)*(1+1/2^2)*(1+1/3^2) := by
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  norm_num at hh hz ⊢
  linarith

end PrimeSquareZeta

/- A localized four-terminal bound for unitary-perfect numbers.
The weighted forest argument is from DPS0340, merged PR 43665.
The balance identity is from adammcarter, merged reduction on H4. -/


/- A rational path-weight certificate for the four-leaf case. -/
namespace FourLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti B_step one_add_le_B)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def cost (p : ℕ) : ℚ := (p:ℚ)*(p+1)/((p:ℚ)^2+1)
def states : Finset ℕ := {5,7,11,13,17,19,23,37,43,67,73,101,103,137,257,401,547,617,823,1009,1021,1093,1459,2017,2467,2917,3083,4111,4933,4937,8167,8221,8821,9623,12101,13633,16333}
def table (p : ℕ) : ℚ :=
  if p=5 then 126132861/100000000 else
  if p=7 then 121331727/100000000 else
  if p=11 then 1736331/1562500 else
  if p=13 then 108331899/100000000 else
  if p=17 then 107349483/100000000 else
  if p=19 then 54657573/50000000 else
  if p=23 then 52601353/50000000 else
  if p=37 then 5206853/5000000 else
  if p=43 then 102706609/100000000 else
  if p=67 then 50868219/50000000 else
  if p=73 then 101470677/100000000 else
  if p=101 then 101140651/100000000 else
  if p=103 then 6324321/6250000 else
  if p=137 then 25252461/25000000 else
  if p=257 then 25106663/25000000 else
  if p=401 then 25065661/25000000 else
  if p=547 then 100283231/100000000 else
  if p=617 then 100225609/100000000 else
  if p=823 then 100145693/100000000 else
  if p=1009 then 100158893/100000000 else
  if p=1021 then 20023647/20000000 else
  if p=1093 then 50050283/50000000 else
  if p=1459 then 25026269/25000000 else
  if p=2017 then 6253739/6250000 else
  if p=2467 then 50031847/50000000 else
  if p=2917 then 100036557/100000000 else
  if p=3083 then 25009729/25000000 else
  if p=4111 then 50019243/50000000 else
  if p=4933 then 20004633/20000000 else
  if p=4937 then 6251519/6250000 else
  if p=8167 then 100020367/100000000 else
  if p=8221 then 100014163/100000000 else
  if p=8821 then 12501667/12500000 else
  if p=9623 then 3125433/3125000 else
  if p=12101 then 12501283/12500000 else
  if p=13633 then 20001867/20000000 else
  if p=16333 then 100008123/100000000 else
  B p
def value (p : ℕ) : ℚ := if p∈states then table p else B p

def Cert (p K : ℕ) : Prop :=
  cost p ≤ value p ∧ value p ≤ B p ∧ 2 ≤ K ∧ cost p * B K ≤ value p ∧
    ∀ j : Fin (K/p+2), 2 ≤ j.val →
      cost p*value (p*j.val-1) ≤ value p ∨
        ∃ d : Fin 228, 2 ≤ d.val ∧ d.val < p*j.val-1 ∧ (p*j.val-1)%d.val=0
instance (p K : ℕ) : Decidable (Cert p K) := by unfold Cert; infer_instance
set_option maxRecDepth 4096 in
theorem cert_5 : Cert 5 23 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_7 : Cert 7 26 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_11 : Cert 11 75 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_13 : Cert 13 170 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_17 : Cert 17 117 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_19 : Cert 19 50 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_23 : Cert 23 200 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_37 : Cert 37 137 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_43 : Cert 43 470 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_67 : Cert 67 763 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_73 : Cert 73 1693 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_101 : Cert 101 1260 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_103 : Cert 103 888 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_137 : Cert 137 708 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_257 : Cert 257 5141 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_401 : Cert 401 14435 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_547 : Cert 547 1990 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_617 : Cert 617 3141 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_823 : Cert 823 8230 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_1009 : Cert 1009 3345 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_1021 : Cert 1021 9821 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_1093 : Cert 1093 21859 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_1459 : Cert 1459 5472 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_2017 : Cert 2017 19485 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_2467 : Cert 2467 8635 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_2917 : Cert 2917 87484 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_3083 : Cert 3083 30825 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_4111 : Cert 4111 14122 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_4933 : Cert 4933 69041 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_4937 : Cert 4937 49359 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_8167 : Cert 8167 24623 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_8221 : Cert 8221 99988 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_8821 : Cert 8821 99978 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_9623 : Cert 9623 57722 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_12101 : Cert 12101 99965 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_13633 : Cert 13633 99989 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_16333 : Cert 16333 99968 := by decide +kernel

set_option maxRecDepth 4096 in
theorem certified {p : ℕ} (hp : p∈states) : ∃ K, Cert p K := by
  simp only [states,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,cert_5⟩
  · exact ⟨_,cert_7⟩
  · exact ⟨_,cert_11⟩
  · exact ⟨_,cert_13⟩
  · exact ⟨_,cert_17⟩
  · exact ⟨_,cert_19⟩
  · exact ⟨_,cert_23⟩
  · exact ⟨_,cert_37⟩
  · exact ⟨_,cert_43⟩
  · exact ⟨_,cert_67⟩
  · exact ⟨_,cert_73⟩
  · exact ⟨_,cert_101⟩
  · exact ⟨_,cert_103⟩
  · exact ⟨_,cert_137⟩
  · exact ⟨_,cert_257⟩
  · exact ⟨_,cert_401⟩
  · exact ⟨_,cert_547⟩
  · exact ⟨_,cert_617⟩
  · exact ⟨_,cert_823⟩
  · exact ⟨_,cert_1009⟩
  · exact ⟨_,cert_1021⟩
  · exact ⟨_,cert_1093⟩
  · exact ⟨_,cert_1459⟩
  · exact ⟨_,cert_2017⟩
  · exact ⟨_,cert_2467⟩
  · exact ⟨_,cert_2917⟩
  · exact ⟨_,cert_3083⟩
  · exact ⟨_,cert_4111⟩
  · exact ⟨_,cert_4933⟩
  · exact ⟨_,cert_4937⟩
  · exact ⟨_,cert_8167⟩
  · exact ⟨_,cert_8221⟩
  · exact ⟨_,cert_8821⟩
  · exact ⟨_,cert_9623⟩
  · exact ⟨_,cert_12101⟩
  · exact ⟨_,cert_13633⟩
  · exact ⟨_,cert_16333⟩

theorem cost_le {p : ℕ} (hp : 0<p) : cost p ≤ 1+1/(p:ℚ) := by
  have pos : (0:ℚ) < p := by exact_mod_cast hp
  unfold cost
  field_simp
  nlinarith only [pos]

theorem value_bounds {p : ℕ} (hp : 2≤p) : cost p ≤ value p ∧ value p ≤ B p := by
  by_cases h : p∈states
  · obtain ⟨K,hh⟩ := certified h
    exact ⟨hh.1,hh.2.1⟩
  · simp only [value,if_neg h]
    exact ⟨(cost_le (by omega)).trans (one_add_le_B hp),le_rfl⟩

theorem value_step {c p : ℕ} (hc : 5≤c) (hp : p.Prime) (h : 2*c≤p+1) (dv : c∣p+1) :
    cost c * value p ≤ value c := by
  have hpos : 0≤cost c := by unfold cost; positivity
  have up := (value_bounds hp.two_le).2
  by_cases mem : c∈states
  · obtain ⟨K,hK⟩ := certified mem
    by_cases big : K≤p
    · exact (mul_le_mul_of_nonneg_left (up.trans (B_anti hK.2.2.1 big)) hpos).trans hK.2.2.2.1
    · obtain ⟨j,eq⟩ := dv
      have hj : 2≤j := by
        by_contra! hn
        interval_cases j <;> simp_all
        all_goals omega
      have jK : j < K/c+2 := by
        have e : c*j ≤ K := by omega
        have := (Nat.le_div_iff_mul_le (show 0<c by omega)).mpr (show j*c≤K by rwa [Nat.mul_comm])
        omega
      have e : c*j-1=p := by omega
      obtain hw | ⟨d,hd,hlt,hm⟩ := hK.2.2.2.2 ⟨j,jK⟩ hj
      · simpa only [e] using hw
      · simp only [e] at hlt hm
        obtain he | he := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm)
        all_goals omega
  · rw [show value c = B c from if_neg mem]
    have nonneg : 0≤value p := (show 0≤cost p by unfold cost; positivity).trans (value_bounds hp.two_le).1
    exact (mul_le_mul (cost_le (by omega)) up nonneg (show 0 ≤ 1+1/(c:ℚ) by positivity)).trans (B_step (by omega) h)

end FourLeaves



-- Weighted forest inequality from merged reduction 43665 by DPS0340.
namespace FourLeaves
theorem path_bound_w (g : ℕ → ℕ) (α β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < α p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, α p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → α (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, α p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hαpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => lt_of_lt_of_le (hαpos p hp) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hαpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : 0 ≤ α q := (hαpos q hqP).le
    have key : α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, α p
        = α q * ∏ p ∈ P.erase q, α p := (Finset.mul_prod_erase P α hqP).symm
      _ ≤ α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
          Finset.mul_prod_erase (P.filter (fun q => g q ∉ P)) β hqL


end FourLeaves

namespace CoreBoundary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
theorem shift_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    ((insert 2 S).biUnion (fun r => (r^n.factorization r+1).primeFactors.erase 2)) ⊆
      S ∪ P.filter (fun c => ∀ p ∈ P, ¬c ∣ p+1) := by
  classical
  intro P c hc
  obtain ⟨r,hr,hd⟩ := mem_biUnion.mp hc
  obtain ⟨hc2,hcf⟩ := mem_erase.mp hd
  obtain ⟨pc,dvdshift,_⟩ := Nat.mem_primeFactors.mp hcf
  have rpf : r ∈ n.primeFactors := by
    rcases mem_insert.mp hr with rfl | hr'
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    · have rp := (hS r).mp hr'
      exact Nat.mem_primeFactors.mpr ⟨rp.1,(dvd_pow_self r (by decide : 2 ≠ 0)).trans rp.2.2,hn.2.ne'⟩
  rw [add_comm] at dvdshift
  have hcn := dvd_of_dvd_two_mul (cop2 pc hc2) (dvd_two_mul_of_src hn rpf dvdshift)
  by_cases hrpt : c ∈ S
  · exact mem_union_left _ hrpt
  apply mem_union_right
  have hcP : c ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨hc2,Nat.mem_primeFactors.mpr ⟨pc,hcn,hn.2.ne'⟩⟩,hrpt⟩
  refine mem_filter.mpr ⟨hcP,?_⟩
  intro p hp hit
  obtain ⟨hpf,hpS⟩ := mem_filter.mp hp
  obtain ⟨hp2,hpn⟩ := mem_erase.mp hpf
  have pp := Nat.prime_of_mem_primeFactors hpn
  have ep := fact_pos hpn
  have en : ¬2 ≤ n.factorization p := fun h => hpS ((hS p).mpr ⟨pp,hp2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  have div : c ∣ 1+p^n.factorization p := by rwa [show n.factorization p=1 by omega,pow_one,add_comm]
  have ne : r ≠ p := by
    rintro rfl
    exact (mem_insert.mp hr).elim hp2 hpS
  have sq := two_src hn rpf hpn ne dvdshift div
  exact hrpt ((hS c).mpr ⟨pc,hc2,(pc.pow_dvd_iff_le_factorization hn.2.ne').mpr (le_fact_of_sq hn.2.ne' pc hc2 sq)⟩)


end CoreBoundary


namespace FourLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

def adjusted (six : Bool) (p : ℕ) : ℚ :=
  if six && (p == 5) then cost 5 else value p

def firstRank (six : Bool) : ℚ := if six then 15/13 else 126132861/100000000
def secondRank : ℚ := 121331727/100000000
def thirdRank : ℚ := 1736331/1562500
def fourthRank : ℚ := 107349483/100000000

theorem adjusted_basic (six : Bool) {p : ℕ} (hp : 5 ≤ p) :
    cost p ≤ adjusted six p ∧ adjusted six p ≤ value p := by
  by_cases e : p=5
  · subst p; cases six <;> simpa [adjusted] using (show cost 5 ≤ value 5 from (value_bounds (by decide +kernel)).1)
  · simp [adjusted,e,(value_bounds (p:=p) (by omega)).1]

theorem adjusted_edge (six : Bool) {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime)
    (grow : 2*c ≤ p+1) (hd : c ∣ p+1) (hn : six=true → c ≠ 5) :
    cost c * adjusted six p ≤ adjusted six c := by
  have le := (mul_le_mul_of_nonneg_left (adjusted_basic six (p:=p) (by omega)).2
      (show 0 ≤ cost c by unfold cost; positivity)).trans (value_step hc hp grow hd)
  cases six <;> simp_all [adjusted]

theorem ordinary_rank (six : Bool) {p : ℕ} (pr : p.Prime) (low : 5 ≤ p)
    (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) (h19 : p ≠ 19) :
    adjusted six p ≤ fourthRank := by
  refine (adjusted_basic six low).2.trans ?_
  by_cases big : 29 ≤ p
  · have cap := (value_bounds pr.two_le).2.trans (B_anti (by decide +kernel : 2 ≤ 29) big)
    exact cap.trans (by decide +kernel)
  · have possible : p=17 ∨ p=23 := by
      have upper : p ≤ 28 := by omega
      interval_cases p <;> norm_num at *
    rcases possible with rfl | rfl <;> decide +kernel


theorem ranked_product (T : Finset ℕ) (six : Bool) (extra : ℕ) (width : T.card ≤ 4+extra)
    (info : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (a : 5 ∈ T → 19 ∉ T) (b : 7 ∈ T → 13 ∉ T) :
    T.prod (adjusted six) ≤ firstRank six*secondRank*thirdRank*fourthRank*fourthRank^extra := by
  classical
  let u : ℕ := if 5 ∈ T then 5 else 19
  let v : ℕ := if 7 ∈ T then 7 else 13
  have hu (p : ℕ) (hp : p ∈ T) : p=u ↔ p=5 ∨ p=19 := by
    by_cases h : 5 ∈ T
    · simp only [u,if_pos h]
      exact ⟨Or.inl,fun e => e.resolve_right (fun eq => a h (eq ▸ hp))⟩
    · simp only [u,if_neg h]
      exact ⟨Or.inr,fun e => e.resolve_left (fun eq => h (eq ▸ hp))⟩
  have hv (p : ℕ) (hp : p ∈ T) : p=v ↔ p=7 ∨ p=13 := by
    by_cases h : 7 ∈ T
    · simp only [v,if_pos h]
      exact ⟨Or.inl,fun e => e.resolve_right (fun eq => b h (eq ▸ hp))⟩
    · simp only [v,if_neg h]
      exact ⟨Or.inr,fun e => e.resolve_left (fun eq => h (eq ▸ hp))⟩
  let r := fourthRank
  have r1 : 1 ≤ r := by decide +kernel
  have r0 : 0 < r := lt_of_lt_of_le zero_lt_one r1
  have f1 : r ≤ firstRank six := by cases six <;> decide +kernel
  have f2 : r ≤ secondRank := by decide +kernel
  have f3 : r ≤ thirdRank := by decide +kernel
  have one (t : ℚ) (h : r ≤ t) : 1 ≤ t/r := (one_le_div r0).mpr h
  have spike (i : ℕ) (t : ℚ) (h : r ≤ t) :
      (∏ p ∈ T, if p=i then t/r else 1) ≤ t/r := by
    by_cases mem : i ∈ T
    · rw [← mul_prod_erase T _ mem]
      have eq : (∏ p ∈ T.erase i, if p=i then t/r else 1)=1 :=
        prod_eq_one fun p hp => if_neg (ne_of_mem_erase hp)
      simp [eq]
    · simpa [mem] using one t h
  have point (p : ℕ) (hp : p ∈ T) : adjusted six p ≤ r *
        (if p=u then firstRank six/r else 1) *
        (if p=v then secondRank/r else 1) *
        (if p=11 then thirdRank/r else 1) := by
    rw [if_congr (hu p hp) rfl rfl, if_congr (hv p hp) rfl rfl]
    dsimp only [r]
    by_cases h1 : p=5 ∨ p=19
    · rcases h1 with rfl | rfl <;> cases six <;> decide +kernel
    by_cases h2 : p=7 ∨ p=13
    · rcases h2 with rfl | rfl <;> cases six <;> decide +kernel
    by_cases h3 : p=11
    · subst p; cases six <;> decide +kernel
    simp only [if_neg h1,if_neg h2,if_neg h3,mul_one]
    exact ordinary_rank six (info p hp).1 (info p hp).2
      (fun e => h1 (Or.inl e)) (fun e => h2 (Or.inl e)) h3
      (fun e => h2 (Or.inr e)) (fun e => h1 (Or.inr e))
  have z (p : ℕ) (hp : p ∈ T) : 0 ≤ adjusted six p :=
    (show 0 ≤ cost p by unfold cost; positivity).trans (adjusted_basic six (info p hp).2).1
  have prod := prod_le_prod z point
  simp only [prod_mul_distrib,prod_const] at prod
  have nsp (i : ℕ) (t : ℚ) (h : r ≤ t) :
      0 ≤ ∏ p ∈ T, if p=i then t/r else 1 :=
    prod_nonneg fun p _ => by split <;> first | exact zero_le_one.trans (one t h) | norm_num
  have m1 := mul_le_mul (pow_le_pow_right₀ r1 width) (spike u _ f1) (nsp u _ f1) (pow_nonneg r0.le (4+extra))
  have m2 := mul_le_mul m1 (spike v _ f2) (nsp v _ f2)
    (mul_nonneg (pow_nonneg r0.le (4+extra)) (zero_le_one.trans (one _ f1)))
  have m3 := mul_le_mul m2 (spike 11 _ f3) (nsp 11 _ f3)
    (mul_nonneg (mul_nonneg (pow_nonneg r0.le (4+extra)) (zero_le_one.trans (one _ f1))) (zero_le_one.trans (one _ f2)))
  exact (prod.trans m3).trans_eq (by dsimp [r]; rw [pow_add]; field_simp [show fourthRank ≠ 0 from r0.ne'])

end FourLeaves


namespace FourSquare
open Finset

def sqCost (p : ℕ) : ℚ := 1+1/(p:ℚ)^2

end FourSquare


namespace FourLeaves
open Finset

theorem forest {P : Finset ℕ} (six : Bool) (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (unique : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (five : six=true → 5 ∈ P → ∀ p ∈ P, ¬5 ∣ p+1) :
    P.prod cost ≤ (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).prod (adjusted six) := by
  classical
  let g := fun p : ℕ => if h : ∃ c ∈ P,c ∣ p+1 then h.choose else 0
  have spec (p : ℕ) (hg : g p ∈ P) : g p ∣ p+1 := by
    by_cases he : ∃ c ∈ P,c ∣ p+1
    · simpa [g,he] using he.choose_spec.2
    · simp [g,he] at hg
      have := (hp 0 hg).2
      omega
  have grow {c p : ℕ} (hc : c ∈ P) (hp' : p ∈ P) (hd : c ∣ p+1) :
      2*c ≤ p+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
        (hp c hc).1 (by have := (hp c hc).2; omega) (hp p hp').1 (by have := (hp p hp').2; omega) hd
  have tEq : P.filter (fun p => g p ∉ P)=P.filter (fun p => ∀ c ∈ P,¬c ∣ p+1) := by
    ext p
    simp only [mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro hg c hc d
      have he : ∃ c ∈ P,c ∣ p+1 := ⟨c,hc,d⟩
      exact hg (by simpa [g,he] using he.choose_spec.1)
    · intro h hg
      exact h _ hg (spec p hg)
  rw [← tEq]
  apply path_bound_w g cost (adjusted six) P.card P rfl
  · intro p h; have : (0:ℚ)<p := by exact_mod_cast (hp p h).1.pos
    unfold cost; positivity
  · intro p h hg
    have := grow hg h (spec p hg)
    have := (hp _ hg).2
    omega
  · intro p h q hq hg eq
    exact unique _ hg p h q hq (spec p hg) (eq ▸ spec q (eq ▸ hg))
  · intro p h; exact (adjusted_basic six (hp p h).2).1
  · intro p h hg
    exact adjusted_edge six (hp _ hg).2 (hp p h).1 (grow hg h (spec p hg)) (spec p hg)
      (fun hs e => five hs (e ▸ hg) p h (e ▸ spec p hg))

theorem binom_tail (x : ℚ) (hx : 0 ≤ x) (k : ℕ) :
    (1+x)^k * (1-(k:ℚ)*x) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    have h : (1+x)*(1-((k:ℚ)+1)*x) ≤ 1-(k:ℚ)*x := by
      nlinarith [mul_nonneg (show 0 ≤ (k:ℚ)+1 by positivity) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) k)).trans ih

/-- A fifth endpoint can be removed from the tail when the exponent of 3 is six. -/
def extraHead (bonus six : Bool) : ℕ := if bonus && six then 1 else 0

def halfScale (bonus six seven : Bool) : ℕ :=
  if six then (if bonus then 57 else 12) else if seven then 1497 else 1058

theorem scale_gt_one (bonus six seven : Bool) : 1 < halfScale bonus six seven := by
  cases bonus <;> cases six <;> cases seven <;> decide

theorem scale_bound (bonus six seven : Bool) : 2*halfScale bonus six seven ≤ 2994 := by
  cases bonus <;> cases six <;> cases seven <;> decide

def coefficient (bonus : Bool) (n : ℕ) : ℕ :=
  2*halfScale bonus (decide (n.factorization 3 = 6)) (decide (n.factorization 3 = 7))

def bonusCount (bonus : Bool) (n : ℕ) : ℕ := extraHead bonus (decide (n.factorization 3 = 6))

theorem ranked_near {P : Finset ℕ} (six : Bool) (W d extra : ℕ) (hd : 1 < d) (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    let L := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
    L.card ≤ W → (L.filter (fun p => p ≤ (2*d)*(W-(4+extra)))).card ≤ 4+extra →
    L.prod (adjusted six) ≤ firstRank six*secondRank*thirdRank*fourthRank*fourthRank^extra*(1 / (1-1/(d:ℚ))) := by
  classical
  intro L hw hn
  let U := W - (4+extra)
  let A := L.filter (fun p => p ≤ (2*d)*U)
  have asub : A ⊆ L := filter_subset _ _
  obtain ⟨S, hAS, ssub, hsize⟩ := exists_subsuperset_card_eq asub
    (le_min (show A.card ≤ 4+extra from hn) (card_le_card asub)) (min_le_right (4+extra) L.card)
  let T := L \ S
  have kc : T.card ≤ U := by
    dsimp only [T, U]
    rw [card_sdiff_of_subset ssub, hsize]
    omega
  have tsub : T ⊆ L := sdiff_subset
  have lip (p : ℕ) (h : p ∈ L) := hp p (mem_filter.mp h).1
  have rank := ranked_product S six extra (hsize.le.trans (min_le_left _ _)) (fun p h => lip p (ssub h))
    (fun h5 h19 => (mem_filter.mp (ssub h19)).2 5 (mem_filter.mp (ssub h5)).1 (by decide))
    (fun h7 h13 => (mem_filter.mp (ssub h13)).2 7 (mem_filter.mp (ssub h7)).1 (by decide))
  have dp : (1:ℚ) < d := by exact_mod_cast hd
  have dpos : (0:ℚ) < d := by linarith
  have invlt : (1:ℚ)/d < 1 := (div_lt_iff₀ dpos).mpr (by linarith)
  have invpos : (0:ℚ) < 1-1/(d:ℚ) := by linarith
  have tail : T.prod (adjusted six) ≤ (1 / (1-1/(d:ℚ))) := by
    by_cases uz : U = 0
    · have empty : T = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [empty, Finset.prod_empty]
      apply (le_div_iff₀ invpos).mpr
      have : 0 ≤ (1:ℚ)/d := by positivity
      linarith
    have wp : 0 < (U : ℚ) := by exact_mod_cast (show 0 < U by omega)
    let x : ℚ := 1/((d:ℚ)*(U:ℚ))
    have hx : 0<x := by dsimp [x]; positivity
    have lx : (U:ℚ)*x = 1/(d:ℚ) := by
      dsimp [x]
      field_simp
    have point (p : ℕ) (ht : p ∈ T) : adjusted six p ≤ 1+x := by
      obtain ⟨hl,hs⟩ := mem_sdiff.mp ht
      have large : (2*d)*U < p := by
        by_contra! h
        exact hs (hAS (mem_filter.mpr ⟨hl,h⟩))
      have rlarge : (2:ℚ)*(d:ℚ)*(U:ℚ)+1 ≤ p := by exact_mod_cast (show (2*d)*U+1≤p by omega)
      have le := ((adjusted_basic six (lip p hl).2).2).trans (value_bounds (lip p hl).1.two_le).2
      refine le.trans ?_
      dsimp [B,x]
      have pp : 0<(p:ℚ)-1 := by
        have hmin : (5:ℚ) ≤ p := by exact_mod_cast (lip p hl).2
        linarith
      rw [div_le_iff₀ pp,add_mul,one_mul,one_div_mul_eq_div]
      have ht : (2:ℚ) ≤ ((p:ℚ)-1)/((d:ℚ)*(U:ℚ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [rlarge]
      linarith
    have le := prod_le_prod (fun p ht => (show 0 ≤ cost p by unfold cost; positivity).trans
        (adjusted_basic six (lip p (tsub ht)).2).1) point
    rw [prod_const] at le
    have pw := pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) kc
    have bin := binom_tail x hx.le U
    have small : (1+x)^U ≤ 1 / (1-1/(d:ℚ)) := by
      apply (le_div_iff₀ invpos).mpr
      simpa only [lx, mul_comm] using bin
    exact le.trans (pw.trans small)
  have eq : L=S ∪ T := (union_sdiff_of_subset ssub).symm
  have dis : Disjoint S T := disjoint_left.mpr fun p hs ht => (mem_sdiff.mp ht).2 hs
  rw [eq,prod_union dis]
  exact mul_le_mul rank tail
    (prod_nonneg fun p ht => (show 0 ≤ cost p by unfold cost; positivity).trans
      (adjusted_basic six (lip p (tsub ht)).2).1)
    (mul_nonneg (by cases six <;> decide +kernel) (pow_nonneg (by decide +kernel : (0:ℚ) ≤ fourthRank) _))


end FourLeaves

namespace FourLeaves
open Finset FourSquare UnitaryFactorWeights

theorem impossible_four {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : 3 ∈ S)
    (he3 : 6 ≤ n.factorization 3) (ha : 15 ≤ n.factorization 2) (Wmax : ℕ) (bonus : Bool) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    let L := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
    L.card ≤ Wmax → (L.filter (fun p => p ≤ coefficient bonus n*(Wmax-(4+bonusCount bonus n)))).card ≤ 4+bonusCount bonus n →
      False := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p ∉ S)
  let R := T.filter (fun p => p ∈ S)
  let W (q : ℕ) := 1 + 1 / (q : ℚ)^n.factorization q
  let L := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
  change L.card ≤ Wmax → (L.filter _).card ≤ 4+bonusCount bonus n → _
  intro hw hnear
  have htp : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ∈ n.primeFactors := by
    intro q hq
    have hpf := Finset.mem_of_mem_erase hq
    exact ⟨Nat.prime_of_mem_primeFactors hpf, Finset.ne_of_mem_erase hq, hpf⟩
  have hmin : ∀ q ∈ T, q ≠ 3 → 5 ≤ q := by
    intro q hq h3q
    obtain ⟨hprime, hne, _⟩ := htp q hq
    have := hprime.two_le
    have ho := hprime.eq_two_or_odd
    omega
  have hPmin : ∀ q ∈ P, 5 ≤ q := by
    intro q hq
    obtain ⟨ht, hns⟩ := Finset.mem_filter.mp hq
    exact hmin q ht (fun e => hns (e ▸ h3))

  let six : Bool := decide (n.factorization 3 = 6)
  let seven : Bool := decide (n.factorization 3 = 7)
  have info (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 5 ≤ p :=
    ⟨(htp p (mem_filter.mp hp).1).1,hPmin p hp⟩
  have five : six=true → 5 ∈ P → ∀ p ∈ P, ¬5 ∣ p+1 := by
    intro eq h5
    have e : n.factorization 3=6 := of_decide_eq_true eq
    have mem : 5 ∈ (insert 2 S).biUnion (fun r => (r^n.factorization r+1).primeFactors.erase 2) :=
      mem_biUnion.mpr ⟨3,mem_insert_of_mem h3,mem_erase.mpr ⟨by decide,by rw [e]; decide +kernel⟩⟩
    rcases mem_union.mp (CoreBoundary.shift_support hn S hS mem) with h | h
    · exact False.elim ((mem_filter.mp h5).2 h)
    · exact (mem_filter.mp h).2
  have hchain := forest six info
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.simple_unique hn hS) five
  have hterm := ranked_near six Wmax (halfScale bonus six seven) (extraHead bonus six) (scale_gt_one bonus six seven) info hw hnear
  let A := firstRank six*secondRank*thirdRank*fourthRank*fourthRank^(extraHead bonus six)*(1/(1-1/(halfScale bonus six seven:ℚ)))
  have leaves : P.prod cost ≤ A := hchain.trans hterm
  have hPW : P.prod W ≤ P.prod sqCost * A := by
    have hle : P.prod W ≤ ∏ p ∈ P, sqCost p * cost p := by
      apply prod_le_prod (f:=W) (fun p _ => by dsimp [W]; positivity)
      intro p hp
      have pr := (info p hp).1
      have pos : 0 < (p:ℚ) := by exact_mod_cast pr.pos
      have eq : sqCost p * cost p = 1+1/(p:ℚ) := by
        unfold sqCost cost
        field_simp
      rw [eq]
      exact factor_le_one pr.one_lt.le
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (htp p (mem_filter.mp hp).1).2.2)
    rw [prod_mul_distrib] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left leaves (prod_nonneg fun p _ => by unfold sqCost; positivity))
  have h3pf := (hS 3).mp h3
  have h3R : 3 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans h3pf.2.2, hn.2.ne'⟩⟩, h3⟩
  let Q := R.erase 3
  have dis : Disjoint Q P := by
    apply Finset.disjoint_left.mpr
    intro p hq hl
    exact (Finset.mem_filter.mp hl).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
  have qinfo (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 5 ≤ p := by
    have h := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
    exact ⟨(htp p h).1,hmin p h (Finset.ne_of_mem_erase hp)⟩
  have uinfo (p : ℕ) (hp : p ∈ Q ∪ P) : p.Prime ∧ 5 ≤ p := by
    rcases Finset.mem_union.mp hp with h | h
    · exact qinfo p h
    · exact info p h
  have tail := PrimeSquareZeta.finite_prime_square_product (Q ∪ P) uinfo
  change (Q ∪ P).prod sqCost ≤ _ at tail
  rw [Finset.prod_union dis] at tail
  have hrest : Q.prod W ≤ Q.prod sqCost := by
    apply Finset.prod_le_prod (f:=W) (g:=sqCost) (fun p _ => by dsimp [W]; positivity)
    intro p hp
    have hh := (hS p).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    exact factor_le_two hh.1.one_lt.le ((hh.1.pow_dvd_iff_le_factorization hn.2.ne').mp hh.2.2)

  have wt (p b : ℕ) (hp : 1 ≤ (p:ℚ)) (hb : b ≤ n.factorization p) :
      W p ≤ 1+1/(p:ℚ)^b := by
    dsimp only [W]
    apply add_le_add_right
    exact one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le zero_lt_one hp) _) (pow_le_pow_right₀ hp hb)
  let e3 : ℕ := if six then 6 else if seven then 7 else 8
  let a2 : ℕ := if seven then 18 else 15
  have hthree : W 3 ≤ 1+1/(3:ℚ)^e3 := by
    apply wt _ _ (by norm_num)
    by_cases h6 : n.factorization 3=6 <;> by_cases h7 : n.factorization 3=7
    all_goals simp [e3,six,seven,h6,h7]
    all_goals omega
  have htwo : W 2 ≤ 1+1/(2:ℚ)^a2 := by
    apply wt _ _ (by norm_num)
    by_cases h7 : n.factorization 3 = 7
    · simpa [a2,seven,h7] using UnitaryBinaryMinimum.eighteen_when_seven hn h7
    · simpa [a2,seven,h7] using ha
  have pos (s : Finset ℕ) : 0 ≤ s.prod sqCost := prod_nonneg fun p _ => by unfold sqCost; positivity
  have hRW : R.prod W ≤ (1+1/(3:ℚ)^e3)*Q.prod sqCost := by
    rw [← mul_prod_erase R W h3R]
    exact mul_le_mul hthree hrest (prod_nonneg (fun p _ => by dsimp [W]; positivity)) (by positivity)
  have bal := weight_eq hn
  change W 2 * ∏ q ∈ T, W q = 2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∈ S) W] at bal
  change W 2 * ((∏ p ∈ R, W p) * ∏ p ∈ P, W p) = 2 at bal
  have eachw (p : ℕ) : 0 ≤ W p := by dsimp [W]; positivity
  have wp (s : Finset ℕ) : 0 ≤ s.prod W := Finset.prod_nonneg (f:=W) (s:=s) (fun p _ => eachw p)

  have bound := mul_le_mul htwo (mul_le_mul hRW hPW (wp P) (mul_nonneg (by positivity) (pos Q)))
    (mul_nonneg (wp R) (wp P)) (by positivity)
  rw [bal] at bound
  have Apos : 0 ≤ A := by dsimp [A]; cases bonus <;> cases six <;> cases seven <;> decide +kernel
  have final : (2:ℚ) ≤ (1+1/(2:ℚ)^a2)*(1+1/(3:ℚ)^e3)*(109427/100000)*A := by
    refine bound.trans ?_
    calc _ = (1+1/(2:ℚ)^a2)*(1+1/(3:ℚ)^e3)*(Q.prod sqCost*P.prod sqCost)*A := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tail (by positivity)) Apos
  have impossible : (1+1/(2:ℚ)^a2)*(1+1/(3:ℚ)^e3)*(109427/100000)*A < 2 := by
    dsimp only [A,e3,a2]
    cases bonus <;> cases six <;> cases seven <;> decide +kernel
  exact (not_lt_of_ge final) impossible

end FourLeaves

namespace TerminalRankRefinement
/-- With the ordinary four-element head, the window coefficients for 3-adic
valuation six, seven, or at least eight are 24, 2994, and 2116. With the
optional fifth head element at valuation six, a sixth terminal is forced. -/
theorem window_by_valuation (bonus : Bool) (W n : ℕ) (up : Erdos1052.IsUnitaryPerfect n) (et : 6≤n.factorization 3) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let L := P.filter (fun p => ∀ q∈P, ¬q∣p+1)
    L.card≤W → 5+FourLeaves.bonusCount bonus n≤(L.filter (fun p => p≤FourLeaves.coefficient bonus n*(W-(4+FourLeaves.bonusCount bonus n)))).card := by
  classical
  intro P L width
  by_contra! few
  have near : (L.filter (fun z => z ≤ FourLeaves.coefficient bonus n*(W-(4+FourLeaves.bonusCount bonus n)))).card ≤ 4+FourLeaves.bonusCount bonus n := by omega
  let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
  have core (p : ℕ) : p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
    constructor
    · intro h
      obtain ⟨pf,h2,he⟩ := Finset.mem_filter.mp h
      have pr := Nat.prime_of_mem_primeFactors pf
      have pos := pr.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors pf)
      exact ⟨pr,h2,(pr.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩
    · rintro ⟨pr,h2,hd⟩
      have d := (pr.pow_dvd_iff_le_factorization up.2.ne').mp hd
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos (by omega),up.2.ne'⟩,h2,by omega⟩
  have eqP : (n.primeFactors.erase 2).filter (fun z => z∉S) = P := by
    ext z
    simp only [P,S,Finset.mem_filter,Finset.mem_erase]
    tauto
  have h3 : 3 ∈ S := (core 3).mpr ⟨Nat.prime_three,by decide,
    (Nat.prime_three.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩
  have h := FourLeaves.impossible_four up core h3 et (UnitaryBinaryMinimum.fifteen_le_binary_exponent up et) W bonus
  dsimp only at h
  rw [eqP] at h
  exact h width near
/-- Five terminals lie in a smaller window when 3 has exponent exactly six. -/
theorem five_when_six (W n : ℕ) (up : Erdos1052.IsUnitaryPerfect n) (et : n.factorization 3 = 6) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let L := P.filter (fun p => ∀ q∈P, ¬q∣p+1)
    L.card≤W → 5≤(L.filter (fun p => p≤24*(W-4))).card := by
  simpa [FourLeaves.coefficient, FourLeaves.halfScale, FourLeaves.bonusCount,
    FourLeaves.extraHead, et] using window_by_valuation false W n up et.ge

/-- Six terminals are within the explicit window when 3 has exponent exactly six. -/
theorem six_when_six (W n : ℕ) (up : Erdos1052.IsUnitaryPerfect n) (et : n.factorization 3 = 6) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let L := P.filter (fun p => ∀ q∈P, ¬q∣p+1)
    L.card≤W → 6≤(L.filter (fun p => p≤114*(W-5))).card := by
  simpa [FourLeaves.coefficient, FourLeaves.halfScale, FourLeaves.bonusCount,
    FourLeaves.extraHead, et] using window_by_valuation true W n up et.ge

end TerminalRankRefinement

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H2_R1.H1 := by
  intro W n hn h6 P L hW
  have h := TerminalRankRefinement.window_by_valuation false W n hn h6 hW
  apply (show 5 ≤ _ from h).trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hm,?_⟩
  have hC : FourLeaves.coefficient false n ≤ 2994 := FourLeaves.scale_bound _ _ _
  have hp0 : p ≤ FourLeaves.coefficient false n*(W-4) := by
    simpa [FourLeaves.bonusCount, FourLeaves.extraHead] using hp'
  have bound := hp0.trans (Nat.mul_le_mul_right (W-4) hC)
  omega
