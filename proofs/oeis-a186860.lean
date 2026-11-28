import OMAStatements.S_oeis_a186860
import Mathlib

-- Credit: @gdyan2022

/-!
Normalize the coefficients of each factor to a probability distribution.
Its mean is 2j/3 and its variance is j(j+3)/18. The normalized product
is a lattice distribution with explicitly known total mass and variance.

We prove a uniform local central limit estimate by Fourier inversion.
At each fixed rescaled frequency, Taylor expansion bounds the error in the
product by a sum of cubic remainders. On an expanding low-frequency window
the product is dominated by a Gaussian. Abel summation controls the rest of
the Fourier period. The Gaussian integral gives the constant uniformly in the
lattice index. Taking the maximum and applying Stirling's formula yields the
asymptotic in the statement.
-/


namespace A186860Moments

open Polynomial Finset OMA.S_oeis_a186860

noncomputable def factor (j : ℕ) : ℕ[X] :=
  ∑ k ∈ range (j+1), C (k+1) * X^k

theorem factor_succ (j : ℕ) : factor (j+1) = factor j + C (j+2) * X^(j+1) := by
  apply sum_range_succ

theorem row_succ (n : ℕ) : row (n+1) = row n * factor n := by
  apply prod_range_succ

theorem factor_mass (j : ℕ) : 2 * (factor j).eval 1 = (j+1)*(j+2) := by
  induction j with
  | zero => simp [factor]
  | succ j ih =>
    rw [factor_succ]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    nlinarith

theorem row_mass_mul (n : ℕ) : 2^n * (row n).eval 1 = n.factorial * (n+1).factorial := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    calc
      _ = (2^n * (row n).eval 1) * (2 * (factor n).eval 1) := by
        rw [row_succ, eval_mul, pow_succ]; ring
      _ = _ := by rw [ih, factor_mass]; simp only [Nat.factorial_succ]; ring

theorem row_mass (n : ℕ) : (row n).eval 1 = n.factorial * (n+1).factorial / 2^n := by
  rw [← row_mass_mul, Nat.mul_div_cancel_left _ (by positivity)]

noncomputable def realPoly (p : ℕ[X]) : ℝ[X] := p.map (Nat.castRingHom ℝ)

theorem real_factor_succ (j : ℕ) :
    realPoly (factor (j+1)) = realPoly (factor j) + C ((j:ℝ)+2) * X^(j+1) := by
  simp [factor_succ,realPoly, C_ofNat]

theorem factor_jets (j : ℕ) :
    let p := realPoly (factor j)
    p.eval 1 = (j+1:ℝ)*(j+2)/2 ∧
    p.derivative.eval 1 = (j+1:ℝ)*(j+2)*j/3 ∧
    p.derivative.derivative.eval 1 = (j+1:ℝ)*(j+2)*j*(j-1)/4 := by
  induction j with
  | zero => norm_num [realPoly,factor]
  | succ j ih =>
    obtain ⟨a,b,c⟩ := ih
    dsimp only
    rw [real_factor_succ]
    simp only [derivative_add, derivative_C_mul_X_pow, eval_add, eval_mul, eval_C, eval_X,
      eval_pow, one_pow, mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, a, b, c]
    constructor
    · ring
    constructor <;> ring

noncomputable def mean (p : ℝ[X]) : ℝ := p.derivative.eval 1 / p.eval 1

noncomputable def variance (p : ℝ[X]) : ℝ :=
  (p.derivative.derivative.eval 1 + p.derivative.eval 1) / p.eval 1 - (mean p)^2

theorem factor_mean_variance (j : ℕ) :
    mean (realPoly (factor j)) = 2*(j:ℝ)/3 ∧
    variance (realPoly (factor j)) = (j:ℝ)*(j+3)/18 := by
  obtain ⟨a,b,c⟩ := factor_jets j
  simp only [mean,variance,a,b,c]
  constructor <;> field_simp <;> first | positivity | ring

theorem mean_variance_mul (p q : ℝ[X]) (hp : p.eval 1 ≠ 0) (hq : q.eval 1 ≠ 0) :
    mean (p*q) = mean p + mean q ∧ variance (p*q) = variance p + variance q := by
  simp only [mean,variance,derivative_mul,derivative_add,eval_mul,eval_add]
  constructor <;> field_simp <;> ring


theorem row_real_mass (n : ℕ) : (realPoly (row n)).eval 1 = (((row n).eval (1 : ℕ) : ℕ) : ℝ) := by
  simp [realPoly, eval_map, eval₂_at_one]

theorem row_real_mass_pos (n : ℕ) : 0 < (realPoly (row n)).eval 1 := by
  rw [row_real_mass]
  exact_mod_cast (show 0 < (row n).eval 1 by
    by_contra! h
    have mass := row_mass_mul n
    have h0 := Nat.eq_zero_of_le_zero h
    rw [h0,mul_zero] at mass
    exact (Nat.mul_pos n.factorial_pos (n+1).factorial_pos).ne' mass.symm)

theorem row_mean_variance (n : ℕ) :
    mean (realPoly (row n)) = n*(n-1:ℝ)/3 ∧
    variance (realPoly (row n)) = n*(n-1:ℝ)*(n+4)/54 := by
  induction n with
  | zero => norm_num [row,realPoly,mean,variance]
  | succ n ih =>
    have hmul : realPoly (row (n+1)) = realPoly (row n) * realPoly (factor n) := by
      simp only [realPoly,row_succ,Polynomial.map_mul]
    have hf : (realPoly (factor n)).eval 1 ≠ 0 := by
      rw [(factor_jets n).1]; positivity
    have ⟨m,v⟩ := mean_variance_mul _ _ (row_real_mass_pos n).ne' hf
    have ⟨fm,fv⟩ := factor_mean_variance n
    rw [hmul, m, v, ih.1, ih.2, fm, fv]
    push_cast
    constructor <;> ring

end A186860Moments
namespace A186860Moments

open Polynomial Finset OMA.S_oeis_a186860 Filter Asymptotics Real
open scoped Asymptotics Topology

lemma mass_formula_real (n : ℕ) :
    (realPoly (row n)).eval 1 = ((n:ℝ)+1)*(n.factorial:ℝ)^2 / (2:ℝ)^n := by
  rw [row_real_mass]
  apply (eq_div_iff (by positivity)).mpr
  have h := row_mass_mul n
  rw [Nat.factorial_succ] at h
  have hc := congrArg (fun a : ℕ => (a:ℝ)) h
  push_cast at hc
  linarith only [hc, show (n.factorial:ℝ) * ((n+1)*n.factorial) = (n+1)*(n.factorial:ℝ)^2 by ring,
    mul_comm ((2:ℝ)^n) (((row n).eval (1:ℕ) : ℕ):ℝ)]

lemma stirling_mass :
    (fun n => (realPoly (row n)).eval 1) ~[atTop]
    fun n : ℕ => (n:ℝ) * (sqrt (2*n*π) * ((n:ℝ)/exp 1)^n)^2 / (2:ℝ)^n := by
  have hnat : (fun n : ℕ => (n:ℝ)+1) ~[atTop] (fun n : ℕ => (n:ℝ)) := by
    apply IsEquivalent.add_const_of_norm_tendsto_atTop (IsEquivalent.refl : (fun n : ℕ => (n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)))
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (hnat.mul (Stirling.factorial_isEquivalent_stirling.pow 2)).div
    (IsEquivalent.refl : (fun n : ℕ => (2:ℝ)^n) ~[atTop] (fun n : ℕ => (2:ℝ)^n))
  exact h.congr_left (Eventually.of_forall fun n => (mass_formula_real n).symm)

lemma scale_identity (n : ℕ) (hn : n ≠ 0) :
    (3*sqrt 3 / (sqrt π * n * sqrt n)) *
       ((n:ℝ) * (sqrt (2*n*π) * ((n:ℝ)/exp 1)^n)^2 / (2:ℝ)^n) =
    (3:ℝ) ^ (3 / 2 : ℝ) * sqrt π * (n:ℝ) ^ (2*(n:ℝ)+1/2) /
      ((2:ℝ)^(n-1)*exp (2*n)) := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have expn : exp (2*(n:ℝ))=((exp 1)^n)^2 := by
    have he : (exp 1)^n=exp (n:ℝ) := by rw [← exp_nat_mul]; simp
    rw [he,← exp_nat_mul]; norm_num
  have three : (3:ℝ)^(3/2:ℝ)=3*sqrt 3 := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num, rpow_add (by norm_num), Real.rpow_one, ← sqrt_eq_rpow]
  have rn : (n:ℝ)^(2*(n:ℝ)+1/2) = ((n:ℝ)^n)^2*sqrt n := by
    rw [rpow_add hnr, ← sqrt_eq_rpow, show 2*(n:ℝ)=((n*2:ℕ):ℝ) by push_cast; ring,
      rpow_natCast, pow_mul]
  have p2 : (2:ℝ)^(n-1) = (2:ℝ)^n/2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pow_succ]
  rw [expn,three,rn,p2,mul_pow,Real.sq_sqrt (by positivity),div_pow]
  have hnS : sqrt (n:ℝ) ≠ 0 := (sqrt_pos.2 hnr).ne'
  have hpS := Real.sq_sqrt Real.pi_pos.le
  have hnSq := Real.sq_sqrt hnr.le
  field_simp [Real.pi_pos, hnr, hnS, exp_pos]
  ring_nf
  simp [hpS,hnSq]
  ring

theorem from_peak
    (peak : (fun n => (largestCoeff n : ℝ) / (realPoly (row n)).eval 1) ~[atTop]
      fun n : ℕ => 3*sqrt 3 / (sqrt π * n * sqrt n)) :
    type_of% @OMA.S_oeis_a186860.main := by
  have h := peak.mul stirling_mass
  refine (h.congr_left (Eventually.of_forall fun n => ?_)).congr_right ?_
  · exact div_mul_cancel₀ _ (row_real_mass_pos n).ne'
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact scale_identity n hn

end A186860Moments

/-! The implication from a uniform Gaussian local limit to the asymptotic height
of the largest coefficient. No unimodality or estimate for the location of the
mode is needed. The local limit itself is a hypothesis. -/

namespace A186860LocalLimit

open Filter Topology OMA.S_oeis_a186860

noncomputable def gaussian (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-- A uniform approximation on the nonnegative integer lattice, with the
normalization of the row already incorporated in `w`. -/
def UniformGaussianApprox (w : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℕ,
    |w n k - gaussian (((k : ℝ) - μ n) / σ n)| < ε

private lemma gaussian_le_peak (x : ℝ) : gaussian x ≤ gaussian 0 := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg x]

private lemma floor_standardized (μ σ : ℕ → ℝ) (hμ : ∀ᶠ n in atTop, 0 ≤ μ n)
    (hσ : Tendsto σ atTop atTop) :
    Tendsto (fun n => ((⌊μ n⌋₊ : ℝ) - μ n) / σ n) atTop (𝓝 0) := by
  have hlo : Tendsto (fun n => (-1 : ℝ) / σ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hσ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hσ.eventually_gt_atTop 0] with n hs
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (μ n)]) hs.le
  · filter_upwards [hμ, hσ.eventually_gt_atTop 0] with n hm hs
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.floor_le hm)) hs.le

/-- A lattice site within one unit of the center realizes the limiting lower
bound. The Gaussian peak gives a uniform upper bound even if modes wander. -/
theorem tendsto_mode (w : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) (mode : ℕ → ℕ)
    (hμ : ∀ᶠ n in atTop, 0 ≤ μ n) (hσ : Tendsto σ atTop atTop)
    (hm : ∀ᶠ n in atTop, ∀ k, w n k ≤ w n (mode n))
    (hu : UniformGaussianApprox w μ σ) :
    Tendsto (fun n => w n (mode n)) atTop (𝓝 (gaussian 0)) := by
  have hc : Continuous gaussian := by unfold gaussian; fun_prop
  have hnear := (hc.tendsto 0).comp (floor_standardized μ σ hμ hσ)
  rw [Metric.tendsto_nhds] at hnear ⊢
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [hm, hu (ε / 2) he, hnear (ε / 2) he] with n hmax herr hcenter
  change dist (gaussian (((⌊μ n⌋₊ : ℝ) - μ n) / σ n)) (gaussian 0) < ε / 2 at hcenter
  rw [Real.dist_eq, abs_lt] at hcenter ⊢
  have hlo := (abs_lt.mp (herr ⌊μ n⌋₊)).1
  have hup := (abs_lt.mp (herr (mode n))).2
  have htop := gaussian_le_peak (((mode n : ℝ) - μ n) / σ n)
  constructor <;> linarith [hmax ⌊μ n⌋₊]

private lemma has_largest_coeff (p : Polynomial ℕ) :
    ∃ k, p.coeff k = p.support.sup p.coeff ∧ ∀ j, p.coeff j ≤ p.coeff k := by
  classical
  by_cases hs : p.support.Nonempty
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup p.support hs p.coeff
    refine ⟨k, hk.symm, fun j => ?_⟩
    rw [← hk]
    by_cases hj : j ∈ p.support
    · exact Finset.le_sup hj
    · simp [Polynomial.notMem_support_iff.mp hj]
  · have hp : p = 0 := by simpa using hs
    simp [hp]

/-- Applied to the exact polynomial rows of A186860, a uniform local limit
for the scaled coefficients yields the Gaussian constant for `largestCoeff`. -/
theorem tendsto_largestCoeff (c μ σ : ℕ → ℝ) (hc : ∀ᶠ n in atTop, 0 ≤ c n)
    (hμ : ∀ᶠ n in atTop, 0 ≤ μ n) (hσ : Tendsto σ atTop atTop)
    (hu : UniformGaussianApprox (fun n k => c n * ((row n).coeff k : ℝ)) μ σ) :
    Tendsto (fun n => c n * (largestCoeff n : ℝ)) atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  choose mode hval hmax using fun n => has_largest_coeff (row n)
  have hm : ∀ᶠ n in atTop, ∀ k : ℕ, c n * ((row n).coeff k : ℝ) ≤
      c n * ((row n).coeff (mode n) : ℝ) := by
    filter_upwards [hc] with n hn k
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax n k) hn
  have h := tendsto_mode (fun n k => c n * ((row n).coeff k : ℝ)) μ σ mode hμ hσ hm hu
  simpa [hval, largestCoeff, gaussian] using h

end A186860LocalLimit
namespace A186860Moments
open OMA.S_oeis_a186860 A186860LocalLimit Polynomial Filter Asymptotics Real
open scoped Topology Asymptotics

noncomputable def center (n : ℕ) : ℝ := n*(n-1:ℝ)/3
noncomputable def stdDev (n : ℕ) : ℝ := sqrt (n*(n-1:ℝ)*(n+4)/54)
noncomputable def sigmaScale (n : ℕ) : ℝ := sqrt ((n:ℝ)^3 / 54)

theorem stdDev_atTop : Tendsto stdDev atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 55] with n hn
  have hn' : 55 ≤ (n:ℝ) := by exact_mod_cast hn
  apply Real.le_sqrt_of_sq_le
  have h := mul_le_mul_of_nonneg_left (show 54 ≤ (n:ℝ)-1 by linarith)
    (show 0 ≤ (n:ℝ)*(n+4) by positivity)
  nlinarith

theorem stdDev_equiv : stdDev ~[atTop] sigmaScale := by
  apply isEquivalent_of_tendsto_one
  have hi : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h4 : Tendsto (fun n : ℕ => 4 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub hi
  have hd := (tendsto_const_nhds (x := (1:ℝ))).add h4
  have hs := (Real.continuous_sqrt.tendsto _).comp (hc.mul hd)
  simp only [sub_zero,add_zero,mul_one,Real.sqrt_one] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  change sqrt ((1-1/(n:ℝ))*(1+4/n)) = sqrt (n*(n-1:ℝ)*(n+4)/54)/sqrt ((n:ℝ)^3/54)
  rw [← Real.sqrt_div (by positivity : 0 ≤ (n:ℝ)*(n-1)*(n+4)/54)]
  congr 1
  field_simp

theorem scale_peak (n : ℕ) (hn : n ≠ 0) :
    (1 / sqrt (2*π)) / sigmaScale n = 3*sqrt 3 /(sqrt π*n*sqrt n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : sqrt ((n:ℝ)^3) = (n:ℝ)*sqrt n := by
    rw [show (n:ℝ)^3 = (n:ℝ)^2*n by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hn'.le]
  have h54 : sqrt 54 = 3*sqrt 3*sqrt 2 := by
    rw [show (54:ℝ)=9*3*2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    norm_num
  rw [sigmaScale,Real.sqrt_div (by positivity),hs,h54,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  field_simp

/-- A uniform lattice Gaussian estimate for these rows is sufficient for the OEIS conjecture. -/
theorem from_uniform
    (hu : UniformGaussianApprox
      (fun n k => (stdDev n / (realPoly (row n)).eval 1) * ((row n).coeff k : ℝ))
      center stdDev) : type_of% @OMA.S_oeis_a186860.main := by
  apply from_peak
  have hc : ∀ᶠ n in atTop, 0 ≤ stdDev n / (realPoly (row n)).eval 1 :=
    Eventually.of_forall fun n => div_nonneg (sqrt_nonneg _) (row_real_mass_pos n).le
  have hm : ∀ᶠ n in atTop, 0 ≤ center n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    dsimp [center]
    positivity
  have ht := tendsto_largestCoeff _ _ _ hc hm stdDev_atTop hu
  have he := (isEquivalent_const_iff_tendsto (by positivity : (1:ℝ)/sqrt (2*π) ≠ 0)).mpr ht
  have h := he.div stdDev_equiv
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [stdDev_atTop.eventually_gt_atTop 0] with n hn
    change (stdDev n / (realPoly (row n)).eval 1 * (largestCoeff n:ℝ)) / stdDev n = _
    field_simp [(row_real_mass_pos n).ne',hn.ne']
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact scale_peak n hn

end A186860Moments

namespace A186860Fourier

open Finset

def weights (j : ℕ) (z : ℂ) : ℂ := ∑ r ∈ range (j+1), ((r:ℂ)+1)*z^r

def geom (j : ℕ) (z : ℂ) : ℂ := ∑ r ∈ range (j+1), z^r

lemma weights_succ (j : ℕ) (z : ℂ) :
    weights (j+1) z = weights j z + ((j:ℂ)+2)*z^(j+1) := by
  simpa [weights, Nat.cast_add, add_assoc, one_add_one_eq_two] using
    (sum_range_succ (fun r : ℕ => ((r:ℂ)+1)*z^r) (j+1))

lemma geom_succ (j : ℕ) (z : ℂ) : geom (j+1) z = geom j z + z^(j+1) :=
  sum_range_succ _ _

theorem abel (j : ℕ) (z : ℂ) :
    (1-z)*weights j z = geom j z - ((j:ℂ)+1)*z^(j+1) := by
  induction j with
  | zero => simp [weights,geom]
  | succ j ih =>
    rw [weights_succ,geom_succ,mul_add,ih,pow_succ z (j+1)]
    push_cast
    ring

theorem weights_bound (j : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    ‖1-z‖*‖weights j z‖ ≤ 2*((j:ℝ)+1) := by
  rw [← norm_mul,abel]
  apply (norm_sub_le _ _).trans
  have hg : ‖geom j z‖ ≤ (j:ℝ)+1 := by
    exact (norm_sum_le _ _).trans_eq (by simp [norm_pow,hz])
  have hl : ‖((j:ℂ)+1)*z^(j+1)‖=(j:ℝ)+1 := by
    rw [norm_mul,norm_pow,hz,one_pow,mul_one]
    exact_mod_cast (Complex.norm_natCast (j+1))
  rw [hl]
  linarith

end A186860Fourier
namespace A186860Fourier
open Finset
noncomputable def unitPoint (t : ℝ) : ℂ := Complex.exp (Complex.I * t)
noncomputable def factorCF (j : ℕ) (t : ℝ) : ℂ := weights j (unitPoint t) / weights j 1
noncomputable def rowCF (n : ℕ) (t : ℝ) : ℂ := ∏ j ∈ range n, factorCF j t

theorem unitPoint_norm (t : ℝ) : ‖unitPoint t‖ = 1 := by
  simp [unitPoint, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem weights_one (j : ℕ) : weights j 1 = ((j:ℂ)+1)*((j:ℂ)+2)/2 := by
  induction j with
  | zero => norm_num [weights]
  | succ j ih => rw [weights_succ, ih]; push_cast; rw [one_pow]; ring

theorem weights_one_norm (j : ℕ) : ‖weights j 1‖ = ((j:ℝ)+1)*((j:ℝ)+2)/2 := by
  rw [weights_one]
  have h : ((j:ℂ)+1)*((j:ℂ)+2)/2 = (((j:ℝ)+1)*((j:ℝ)+2)/2 : ℝ) := by push_cast; rfl
  rw [h,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem factorCF_norm_le_one (j : ℕ) (t : ℝ) : ‖factorCF j t‖ ≤ 1 := by
  have hsum : (∑ r ∈ range (j+1), ((r:ℝ)+1)) = ((j:ℝ)+1)*((j:ℝ)+2)/2 := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [factorCF, norm_div, weights_one_norm, div_le_one (by positivity)]
  unfold weights
  have hterm (r : ℕ) : ‖((r:ℂ)+1)*unitPoint t ^ r‖ = (r:ℝ)+1 := by
    rw [norm_mul,norm_pow,unitPoint_norm,one_pow,mul_one]
    exact_mod_cast Complex.norm_natCast (r+1)
  exact (norm_sum_le _ _).trans_eq (by simp_rw [hterm]; exact hsum)

theorem chord_lower {t : ℝ} (ht : |t| ≤ Real.pi) :
    2/Real.pi * |t| ≤ ‖1 - unitPoint t‖ := by
  have ht' : |t/2| ≤ Real.pi/2 := by rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))]; linarith
  have h := Real.mul_abs_le_abs_sin ht'
  rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))] at h
  rw [norm_sub_rev,unitPoint,Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  linarith

theorem factorCF_norm_le_quarter {j n : ℕ} {t : ℝ} (hj : n / 2 ≤ j)
    (ht : 16*Real.pi ≤ (n:ℝ)*|t|) (hu : |t| ≤ Real.pi) : ‖factorCF j t‖ ≤ 1/4 := by
  have hj' : (n:ℝ) ≤ 2*((j:ℝ)+2) := by exact_mod_cast (show n ≤ 2*(j+2) by omega)
  have hprod := (mul_le_mul_of_nonneg_right hj' (abs_nonneg t))
  have hlo : 16 ≤ ((j:ℝ)+2)*(2/Real.pi*|t|) := by
    calc
      16 ≤ ((j:ℝ)+2)*2*|t|/Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith)
      _ = _ := by ring
  have hch : 16 ≤ ((j:ℝ)+2)*‖1-unitPoint t‖ := hlo.trans (mul_le_mul_of_nonneg_left (chord_lower hu) (by positivity))
  have hp : 0 < ‖1 - unitPoint t‖ := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (j:ℝ)+2) h; linarith
  have hb := weights_bound j (unitPoint t) (unitPoint_norm t)
  rw [factorCF,norm_div,weights_one_norm,div_le_iff₀ (by positivity)]
  apply (le_of_mul_le_mul_left _ hp)
  nlinarith [mul_le_mul_of_nonneg_left hch (by positivity : 0 ≤ (j:ℝ)+1)]

theorem rowCF_norm_le_high {n : ℕ} {t : ℝ} (ht : 16*Real.pi ≤ (n:ℝ)*|t|)
    (hu : |t| ≤ Real.pi) : ‖rowCF n t‖ ≤ (1/4:ℝ)^(n-n/2) := by
  have hn : n / 2 + (n - n / 2) = n := by omega
  unfold rowCF
  rw [← hn] at ⊢
  rw [prod_range_add,norm_mul,Complex.norm_prod,Complex.norm_prod,hn]
  have first : (∏ j ∈ range (n/2), ‖factorCF j t‖) ≤ 1 := prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => factorCF_norm_le_one _ t)
  have last : (∏ j ∈ range (n-n/2), ‖factorCF (n/2+j) t‖) ≤ (1/4:ℝ)^(n-n/2) := by
    simpa using prod_le_prod (s := range (n-n/2)) (g := fun _ => (1/4:ℝ)) (fun _ _ => norm_nonneg _) (fun j _ => factorCF_norm_le_quarter (n := n) (j := n/2+j) (by omega) ht hu)
  simpa using mul_le_mul first last (by positivity) zero_le_one

end A186860Fourier
namespace A186860Fourier
open Finset Polynomial OMA.S_oeis_a186860 MeasureTheory Filter
open scoped Topology

theorem eval_row (n : ℕ) (z : ℂ) : (row n).eval₂ (Nat.castRingHom ℂ) z = ∏ j ∈ range n, weights j z := by
  simp [row,weights,eval₂_finsetProd,eval₂_finsetSum,eval₂_mul,eval₂_pow]

theorem rowCF_eval (n : ℕ) (t : ℝ) :
    rowCF n t = (row n).eval₂ (Nat.castRingHom ℂ) (unitPoint t) / ((row n).eval 1 : ℕ) := by
  have h := eval_row n 1
  rw [eval₂_at_one] at h
  simpa [rowCF, factorCF, eval_row, Finset.prod_div_distrib] using
    (congrArg (fun u : ℂ => (∏ j ∈ range n, weights j (unitPoint t))/u) h).symm

def highRegion (n : ℕ) : Set ℝ := {t | 16 * Real.pi ≤ (n:ℝ) * |t| ∧ |t| ≤ Real.pi}

theorem high_integral_bound (n : ℕ) :
    (∫ t in highRegion n, ‖rowCF n t‖) ≤ 2*Real.pi*(1/2:ℝ)^n := by
  have hsub : highRegion n ⊆ Set.Icc (-Real.pi) Real.pi := fun _ h => abs_le.mp h.2
  have hvol : volume.real (highRegion n) ≤ 2*Real.pi := by
    refine (measureReal_mono hsub (isCompact_Icc.measure_lt_top.ne)).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by linarith [Real.pi_pos])]; ring
  have habs := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := highRegion n) (f := fun t => ‖rowCF n t‖)
    (C := (1/4:ℝ)^(n-n/2)) (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top) (fun t ht => by
      simpa using rowCF_norm_le_high ht.1 ht.2)
  have hexp : (1/4:ℝ)^(n-n/2) ≤ (1/2:ℝ)^n := by
    rw [show (1/4:ℝ) = (1/2:ℝ)^2 by norm_num, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (Real.le_norm_self _).trans (habs.trans (by nlinarith [mul_le_mul hexp hvol (measureReal_nonneg) (by positivity)]))

theorem scaled_high_integral_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)*(n-1)*(n+4)/54) * ∫ t in highRegion n, ‖rowCF n t‖) atTop (𝓝 0) := by
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul (2*Real.pi)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt ((n:ℝ)*(n-1)*(n+4)/54) ≤ (n:ℝ)^2 := by
    apply (Real.sqrt_le_left (sq_nonneg _)).2
    nlinarith [pow_nonneg (by positivity : 0 ≤ (n:ℝ)) 2, pow_nonneg (by positivity : 0 ≤ (n:ℝ)) 3,
      mul_nonneg (sub_nonneg.mpr hn') (pow_nonneg (by positivity : 0 ≤ (n:ℝ)) 3)]
  have hh := mul_le_mul hs (high_integral_bound n) (integral_nonneg (fun t => norm_nonneg (rowCF n t))) (sq_nonneg _)
  calc
    _ ≤ _ := hh
    _ = _ := by ring

end A186860Fourier
namespace A186860Fourier
open Finset

theorem unitPoint_pow (b : ℕ) (t : ℝ) : unitPoint t ^ b = unitPoint (b*t) := by
  unfold unitPoint
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem chord_plus_upper {u : ℝ} (hu : |u| ≤ Real.pi) :
    ‖1 + unitPoint u‖ ≤ 2 - (u / Real.pi)^2 := by
  have hp := parallelogram_law_with_norm ℝ (1:ℂ) (unitPoint u)
  rw [norm_one,unitPoint_norm] at hp
  have hc : 2*(|u|/Real.pi) ≤ ‖1-unitPoint u‖ := by convert chord_lower hu using 1 <;> ring
  have hs := sq_le_sq' (by linarith [abs_nonneg (u/Real.pi), show 0 ≤ |u|/Real.pi by positivity, norm_nonneg (1-unitPoint u)]) hc
  have hu' := norm_add_le (1:ℂ) (unitPoint u)
  rw [norm_one, unitPoint_norm] at hu'
  have hu'' : 0 ≤ 2 - ‖1 + unitPoint u‖ := by linarith
  have habs : (|u| / Real.pi)^2 = (u/Real.pi)^2 := by rw [div_pow,div_pow,sq_abs]
  nlinarith [sq_nonneg (2-‖1+unitPoint u‖), show (2*(|u|/Real.pi))^2 = 4*(u/Real.pi)^2 by rw [mul_pow,habs]; ring]

theorem weights_double (m : ℕ) (z : ℂ) : weights (2*m+1) z =
    (1+z^(m+1))*weights m z + ((m:ℂ)+1)*z^(m+1)*geom m z := by
  unfold weights geom
  rw [show 2*m+1+1=m+1+(m+1) by omega,sum_range_add]
  simp only [add_mul,one_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  funext i
  push_cast; rw [pow_add]; ring

theorem weights_norm_le_mass (j : ℕ) (t : ℝ) : ‖weights j (unitPoint t)‖ ≤ ‖weights j 1‖ := by
  have h := factorCF_norm_le_one j t
  rw [factorCF,norm_div,div_le_one (by rw [weights_one_norm]; positivity)] at h
  exact h

theorem geom_norm_le (m : ℕ) (t : ℝ) : ‖geom m (unitPoint t)‖ ≤ (m:ℝ)+1 := by
  unfold geom
  exact (norm_sum_le _ _).trans_eq (by simp [norm_pow,unitPoint_norm])

theorem factorCF_odd_le {m : ℕ} {t : ℝ} (ht : |((m:ℝ)+1)*t| ≤ Real.pi) :
    ‖factorCF (2*m+1) t‖ ≤ Real.exp (-((((m:ℝ)+1)*t/Real.pi)^2)/4) := by
  let u : ℝ := ((m:ℝ)+1)*t
  have pu : unitPoint t^(m+1) = unitPoint u := by simpa [u] using unitPoint_pow (m+1) t
  have huv := chord_plus_upper (u := u) ht
  have hd := norm_add_le ((1+unitPoint t^(m+1))*weights m (unitPoint t))
    (((m:ℂ)+1)*unitPoint t^(m+1)*geom m (unitPoint t))
  rw [← weights_double, norm_mul,norm_mul,norm_mul,pu,unitPoint_norm,mul_one] at hd
  have hm : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by exact_mod_cast Complex.norm_natCast (m+1)
  rw [hm] at hd
  have hw := weights_norm_le_mass m t
  rw [weights_one_norm] at hw
  have hfirst := mul_le_mul huv hw (norm_nonneg _) (by linarith [norm_nonneg (1+unitPoint u)])
  have hsecond := mul_le_mul_of_nonneg_left (geom_norm_le m t) (by positivity : 0 ≤ (m:ℝ)+1)
  apply le_trans _ (Real.add_one_le_exp (-((u/Real.pi)^2)/4))
  rw [factorCF,norm_div,div_le_iff₀ (by rw [weights_one_norm]; positivity), weights_one_norm]
  push_cast
  nlinarith [mul_nonneg (sq_nonneg (u/Real.pi)) (by positivity : (0:ℝ) ≤ (m:ℝ)+1)]

end A186860Fourier
namespace A186860Fourier
open Finset Filter MeasureTheory
open scoped Topology

theorem rowCF_succ (n : ℕ) (t : ℝ) : rowCF (n+1) t = rowCF n t * factorCF n t := prod_range_succ _ _

theorem rowCF_norm_antitone (t : ℝ) : Antitone (fun n => ‖rowCF n t‖) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [rowCF_succ,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (factorCF_norm_le_one _ t)

theorem rowCF_norm_le_gauss_pairs (q : ℕ) (t : ℝ) (ht : (q:ℝ)*|t| ≤ Real.pi) :
    ‖rowCF (2*q) t‖ ≤ Real.exp (-((q:ℝ)^3 * (t/Real.pi)^2)/12) := by
  induction q with
  | zero => simp [rowCF]
  | succ q ih =>
    have hq : (q:ℝ)*|t| ≤ Real.pi := by push_cast at ht; nlinarith [abs_nonneg t]
    have hm : |((q:ℝ)+1)*t| ≤ Real.pi := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)+1)]; simpa using ht
    rw [show 2*(q+1) = (2*q+1)+1 by omega, rowCF_succ, norm_mul]
    have hp := (rowCF_norm_antitone t (show 2*q ≤ 2*q+1 by omega)).trans (ih hq)
    refine (mul_le_mul hp (factorCF_odd_le hm) (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    push_cast
    have hcube : 0 ≤ (3*(q:ℝ)+2)*(t/Real.pi)^2 := by positivity
    rw [show (((q:ℝ)+1)*t/Real.pi)^2 = ((q:ℝ)+1)^2*(t/Real.pi)^2 by ring]
    nlinarith

/-- Uniform Gaussian domination on the low and intermediate frequencies. -/
theorem rowCF_norm_le_gaussian {n : ℕ} {t : ℝ} (hn : 32 ≤ n) (ht : (n:ℝ)*|t| ≤ 16*Real.pi) :
    ‖rowCF n t‖ ≤ Real.exp (-((n:ℝ)^3*t^2)/(12*32^3*Real.pi^2)) := by
  let q := n/16
  have hqsmall : 16*(q:ℝ) ≤ n := by exact_mod_cast (show 16*q ≤ n by dsimp [q]; omega)
  have hqlarge : (n:ℝ) ≤ 32*q := by exact_mod_cast (show n ≤ 32*q by dsimp [q]; omega)
  have hqt : (q:ℝ)*|t| ≤ Real.pi := by nlinarith [mul_le_mul_of_nonneg_right hqsmall (abs_nonneg t)]
  have hqn : 2*q ≤ n := by dsimp [q]; omega
  refine ((rowCF_norm_antitone t hqn).trans (rowCF_norm_le_gauss_pairs q t hqt)).trans ?_
  rw [Real.exp_le_exp]
  have hpower := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n) hqlarge 3
  have hprod := mul_le_mul_of_nonneg_right hpower (sq_nonneg t)
  rw [div_pow]
  have hp : 0 < Real.pi^2 := by positivity
  apply (le_div_iff₀ (by positivity)).2
  field_simp [hp.ne']
  nlinarith

theorem scaled_rowCF_norm_le_gaussian {n : ℕ} {s : ℝ} (hn : 32 ≤ n)
    (ht : (n:ℝ) * |s / Real.sqrt ((n:ℝ)*(n-1)*(n+4)/54)| ≤ 16*Real.pi) :
    ‖rowCF n (s/Real.sqrt ((n:ℝ)*(n-1)*(n+4)/54))‖ ≤ Real.exp (-s^2 / (12*32^3*Real.pi^2)) := by
  refine (rowCF_norm_le_gaussian hn ht).trans ?_
  rw [Real.exp_le_exp]
  have hnr : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hvar : 0 < (n:ℝ)*(n-1)*(n+4)/54 := by
    have ha : 0 < (n:ℝ)-1 := by linarith
    have hb : 0 < (n:ℝ) := by linarith
    positivity
  have hs : (n:ℝ)*(n-1)*(n+4)/54 ≤ (n:ℝ)^3 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ)-1 by linarith) (sq_nonneg (n:ℝ))]
  rw [div_pow,Real.sq_sqrt hvar.le]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← mul_div_assoc,neg_le_neg_iff,le_div_iff₀ hvar]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hs (sq_nonneg s)

end A186860Fourier

namespace A186860Inversion
open MeasureTheory Polynomial Real
open scoped Interval

noncomputable def phase (k : ℤ) (t : ℝ) : ℂ := Complex.exp ((k : ℂ) * Complex.I * t)

lemma integral_phase (m : ℤ) :
    (∫ t in -Real.pi..Real.pi, phase m t) = if m = 0 then (2*Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase, two_mul]
  · rw [if_neg hm]
    unfold phase
    rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero)]
    have h : (m:ℂ)*Complex.I*(Real.pi:ℂ) = (m:ℂ)*Complex.I*((-Real.pi:ℝ):ℂ) + (m:ℂ)*(2*Real.pi*Complex.I) := by push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    simp

lemma coefficient_inversion (p : ℕ[X]) (k : ℕ) :
    (∫ t in -Real.pi..Real.pi, p.eval₂ (Nat.castRingHom ℂ) (phase 1 t) * phase (-(k:ℤ)) t) =
       (2*Real.pi:ℂ) * (p.coeff k:ℂ) := by
  classical
  have hexp (j : ℕ) (t : ℝ) : (phase 1 t)^j * phase (-(k:ℤ)) t = phase ((j:ℤ)-k) t := by
    unfold phase
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexpand (t : ℝ) : p.eval₂ (Nat.castRingHom ℂ) (phase 1 t) * phase (-(k:ℤ)) t =
      ∑ j ∈ p.support, (p.coeff j:ℂ)*phase ((j:ℤ)-k) t := by
    rw [eval₂_eq_sum, Polynomial.sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_assoc, hexp]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by unfold phase; fun_prop) ..)]
  simp_rw [intervalIntegral.integral_const_mul, integral_phase]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single_of_mem k hk]
    · simp [mul_comm]
    · intro j _ hj
      have hh : (j:ℤ)-k ≠ 0 := by omega
      simp [hh]
  · have hc := Polynomial.notMem_support_iff.mp hk
    rw [hc]
    simp only [Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hh : (j:ℤ)-k ≠ 0 := by
      intro he
      have heq : j = k := by omega
      exact hk (heq ▸ hj)
    simp [hh]

end A186860Inversion

namespace A186860Inversion
open MeasureTheory Real
noncomputable def kernel (x t : ℝ) : ℂ := Complex.exp ((-(x*t) : ℝ) * Complex.I)
noncomputable def transform (f : ℝ → ℂ) (x : ℝ) := ∫ t : ℝ, f t * kernel x t

lemma kernel_norm (x t : ℝ) : ‖kernel x t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

lemma integrable_kernel {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun t => f t * kernel x t) := by
  apply hf.mul_bdd (c := 1)
  · apply Continuous.aestronglyMeasurable
    unfold kernel
    fun_prop
  · exact Filter.Eventually.of_forall fun t => (kernel_norm x t).le

lemma transform_sub_le {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    ‖transform f x - transform g x‖ ≤ ∫ t : ℝ, ‖f t - g t‖ := by
  unfold transform
  rw [← integral_sub (integrable_kernel hf x) (integrable_kernel hg x)]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  change ‖f t * kernel x t - g t * kernel x t‖ = ‖f t - g t‖
  rw [← sub_mul, norm_mul, kernel_norm, mul_one]

noncomputable def gaussian (t : ℝ) : ℂ := (Real.exp (-t^2/2) : ℝ)

lemma transform_gaussian (x : ℝ) : transform gaussian x =
    ((Real.sqrt (2*Real.pi)*Real.exp (-x^2/2) : ℝ) : ℂ) := by
  have hintegrand (t : ℝ) : gaussian t * kernel x t =
      Complex.exp ((-(1/2 : ℂ))*t^2 + (-(x:ℂ)*Complex.I)*t + 0) := by
    unfold gaussian kernel
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold transform
  simp_rw [hintegrand]
  rw [integral_cexp_quadratic (b := -(1/2:ℂ)) (by norm_num)]
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ 2*π)]
    push_cast
    norm_num <;> ring
  · congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq] <;> ring

end A186860Inversion


namespace A186860Inversion
open MeasureTheory Real Polynomial Set

noncomputable def window (p : ℕ[X]) (μ σ : ℝ) : ℝ → ℂ :=
  (Ioc (-Real.pi*σ) (Real.pi*σ)).indicator fun s =>
    p.eval₂ (Nat.castRingHom ℂ) (phase 1 (s/σ)) / ((p.eval (1 : ℕ) : ℕ) : ℂ) * kernel μ (s/σ)

lemma transform_window (p : ℕ[X]) (μ σ : ℝ) (hσ : 0 < σ) (k : ℕ) :
    transform (window p μ σ) (((k:ℝ)-μ)/σ) =
      (σ : ℂ)*((2*Real.pi:ℂ)*(p.coeff k:ℂ))/((p.eval (1 : ℕ) : ℕ) : ℂ) := by
  have ph (s : ℝ) : kernel μ (s/σ) * kernel (((k:ℝ)-μ)/σ) s = phase (-(k:ℤ)) (s/σ) := by
    unfold kernel phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  let F (t : ℝ) := p.eval₂ (Nat.castRingHom ℂ) (phase 1 t) * phase (-(k:ℤ)) t
  have shape : (fun s => window p μ σ s * kernel (((k:ℝ)-μ)/σ) s) =
      (Ioc (-Real.pi*σ) (Real.pi*σ)).indicator (fun s => F (s/σ)/((p.eval (1 : ℕ) : ℕ) : ℂ)) := by
    funext s
    by_cases h : s ∈ Ioc (-Real.pi*σ) (Real.pi*σ)
    · simp only [window, indicator_of_mem h, mul_assoc, ph, F]
      ring
    · simp only [window, indicator_of_notMem h, zero_mul]
  unfold transform
  rw [shape, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (show -Real.pi*σ ≤ Real.pi*σ by nlinarith [Real.pi_pos]),
    intervalIntegral.integral_div, intervalIntegral.integral_comp_div F hσ.ne']
  rw [mul_div_cancel_right₀ _ hσ.ne', mul_div_cancel_right₀ _ hσ.ne']
  change _ • (∫ t in -π..π, p.eval₂ (Nat.castRingHom ℂ) (phase 1 t) * phase (-(k:ℤ)) t) / _ = _
  rw [coefficient_inversion, Complex.real_smul]

end A186860Inversion

namespace A186860Inversion
open MeasureTheory Polynomial Real Set

lemma window_integrable (p : ℕ[X]) (μ σ : ℝ) : Integrable (window p μ σ) := by
  unfold window
  apply (integrable_indicator_iff measurableSet_Ioc).2
  apply IntegrableOn.mono_set (t := Icc (-π*σ) (π*σ)) _ Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  apply Continuous.continuousOn
  simp_rw [eval₂_eq_sum, Polynomial.sum]
  unfold phase kernel
  fun_prop

lemma gaussian_integrable : Integrable gaussian := by
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).ofReal (𝕜 := ℂ)
  convert h using 1
  funext x
  unfold gaussian
  congr 2 <;> ring

lemma coefficient_gaussian_bound (p : ℕ[X]) (μ σ : ℝ) (hσ : 0 < σ) (k : ℕ) :
    |σ / ((p.eval 1:ℕ):ℝ) * (p.coeff k : ℝ) -
      (1 / Real.sqrt (2*π)) * Real.exp (-(((k:ℝ)-μ)/σ)^2/2)| ≤
      (∫ t : ℝ, ‖window p μ σ t - gaussian t‖) / (2*π) := by
  let x := ((k:ℝ)-μ)/σ
  have h := transform_sub_le (window_integrable p μ σ) gaussian_integrable x
  rw [transform_window p μ σ hσ k, transform_gaussian] at h
  have hr : 0 < 2*π := by positivity
  have hs : Real.sqrt (2*π)*Real.sqrt (2*π) = 2*π := Real.mul_self_sqrt hr.le
  have hn : Real.sqrt (2*π) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have scale : (2*π)*(1/Real.sqrt (2*π)) = Real.sqrt (2*π) := by field_simp; nlinarith
  have real_bound : |σ * ((2*π)*(p.coeff k:ℝ)) / ((p.eval 1:ℕ):ℝ) -
       (Real.sqrt (2*π)*Real.exp (-x^2/2))| ≤ ∫ t : ℝ, ‖window p μ σ t - gaussian t‖ := by
    rw [← Real.norm_eq_abs]
    rw [← Complex.norm_real]
    simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] using h
  apply (le_div_iff₀ hr).2
  calc
    _ = |(2*π) * (σ / ((p.eval 1:ℕ):ℝ) * (p.coeff k:ℝ) -
          1 / Real.sqrt (2*π) * Real.exp (-x^2/2))| := by rw [abs_mul, abs_of_pos hr, mul_comm]
    _ = _ := by congr 1; rw [mul_sub, ← mul_assoc (2*π) (1/Real.sqrt _) _, scale]; ring
    _ ≤ _ := real_bound

end A186860Inversion
namespace A186860Fourier
open A186860Moments A186860Inversion OMA.S_oeis_a186860 Filter MeasureTheory Real Set
open scoped Topology

noncomputable def centeredCF (n : ℕ) (s : ℝ) : ℂ := rowCF n (s/stdDev n) * kernel (center n) (s/stdDev n)

private def innerBand (n : ℕ) : Set ℝ := {s | (n:ℝ)*|s/stdDev n| ≤ 16*π} ∩ Ioc (-π*stdDev n) (π*stdDev n)

private noncomputable def innerCF (n : ℕ) : ℝ → ℂ := (innerBand n).indicator (centeredCF n)

private theorem measurable_innerBand (n : ℕ) : MeasurableSet (innerBand n) :=
  (measurableSet_le (by fun_prop) (by fun_prop)).inter measurableSet_Ioc

private theorem rowCF_cont (n : ℕ) : Continuous (rowCF n) := by
  unfold rowCF factorCF weights unitPoint
  fun_prop

private theorem centeredCF_cont (n : ℕ) : Continuous (centeredCF n) := by
  unfold centeredCF kernel
  apply Continuous.mul ((rowCF_cont n).comp (by fun_prop))
  fun_prop

private theorem gaussian_norm (s : ℝ) : ‖gaussian s‖ = Real.exp (-s^2/2) := by
  rw [gaussian,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]

private theorem eventually_inner (s : ℝ) : ∀ᶠ n in atTop, s ∈ innerBand n := by
  obtain ⟨N,hN⟩ := exists_nat_ge (54*s^2+2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn htwo
  have hn' : 54*s^2+2 ≤ (n:ℝ) := hN.trans (by exact_mod_cast hn)
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast htwo
  have hnpos : (0:ℝ) < n := by linarith
  have hv : 0 < stdDev n := by
    unfold stdDev
    have ha : (0:ℝ) < n-1 := by linarith
    positivity
  have hsq : (n:ℝ)*|s| ≤ stdDev n := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_abs,le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left (show 54*s^2 ≤ (n:ℝ)-1 by linarith) (sq_nonneg (n:ℝ))
    have h2 := mul_nonneg (show (0:ℝ) ≤ n by positivity) (show (0:ℝ) ≤ n-1 by linarith)
    nlinarith
  have hquot : (n:ℝ)*|s/stdDev n| ≤ 1 := by
    rw [abs_div,abs_of_pos hv,← mul_div_assoc,div_le_one hv]; exact hsq
  have hsmall : |s/stdDev n| < π := by nlinarith [mul_le_mul_of_nonneg_right hnr (abs_nonneg (s/stdDev n)), Real.pi_gt_three]
  refine ⟨by dsimp; linarith [Real.pi_gt_three], ?_⟩
  obtain ⟨a,b⟩ := abs_lt.mp hsmall
  exact ⟨(lt_div_iff₀ hv).mp a, (div_le_iff₀ hv).mp b.le⟩

private noncomputable def majorant (s : ℝ) : ℝ := Real.exp (-s^2/(12*32^3*π^2)) + Real.exp (-s^2/2)

private theorem majorant_integrable : Integrable majorant := by
  have h (c : ℝ) (hc : 0<c) : Integrable (fun s : ℝ => Real.exp (-s^2/c)) := by
    convert integrable_exp_neg_mul_sq (inv_pos.mpr hc) using 1; congr 1; funext s; congr 1; ring
  exact (h _ (by positivity)).add (h _ (by positivity))

private theorem inner_diff_bound {n : ℕ} (hn : 32≤n) (s : ℝ) : ‖innerCF n s - gaussian s‖ ≤ majorant s := by
  apply (norm_sub_le _ _).trans
  rw [gaussian_norm]
  unfold majorant
  apply add_le_add_left
  by_cases hi : s ∈ innerBand n
  · rw [innerCF,indicator_of_mem hi,centeredCF,norm_mul,kernel_norm,mul_one]
    exact scaled_rowCF_norm_le_gaussian hn hi.1
  · simp only [innerCF,indicator_of_notMem hi,norm_zero]
    exact Real.exp_nonneg _

private theorem inner_diff_meas (n : ℕ) : AEStronglyMeasurable (fun s => ‖innerCF n s - gaussian s‖) volume := by
  apply AEStronglyMeasurable.norm
  exact ((centeredCF_cont n).aestronglyMeasurable.indicator (measurable_innerBand n)).sub (by unfold gaussian; fun_prop)

private theorem inner_diff_tendsto
    (hpoint : ∀ s, Tendsto (fun n => centeredCF n s) atTop (𝓝 (gaussian s))) :
    Tendsto (fun n => ∫ s, ‖innerCF n s - gaussian s‖) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (F:= fun n s => ‖innerCF n s - gaussian s‖) (f:=fun _ => (0:ℝ)) majorant
    (.of_forall inner_diff_meas) (by
      filter_upwards [eventually_ge_atTop 32] with n hn
      exact .of_forall fun s => by simpa using inner_diff_bound hn s) majorant_integrable (by
      apply Eventually.of_forall
      intro s
      have h0 := ((hpoint s).sub (tendsto_const_nhds (x:=gaussian s))).norm
      simp only [sub_self,norm_zero] at h0
      exact h0.congr' ((eventually_inner s).mono fun n hn => by simp [innerCF,hn]))
  simpa using h

end A186860Fourier
namespace A186860Fourier
open A186860Moments A186860Inversion OMA.S_oeis_a186860 Filter MeasureTheory Real Set
open scoped Topology

private theorem window_eq (n : ℕ) : window (row n) (center n) (stdDev n) =
    (Ioc (-π*stdDev n) (π*stdDev n)).indicator (centeredCF n) := by
  unfold window centeredCF
  congr 1; funext s
  rw [rowCF_eval]
  simp [phase,unitPoint]

private theorem high_meas (n : ℕ) : MeasurableSet (highRegion n) := by
  change MeasurableSet ({t : ℝ | 16*π ≤ (n:ℝ)*|t|} ∩ {t : ℝ | |t| ≤ π})
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))

private noncomputable def highWeight (n : ℕ) : ℝ → ℝ := (highRegion n).indicator fun t => ‖rowCF n t‖

private theorem high_nonneg (n : ℕ) (t : ℝ) : 0 ≤ highWeight n t :=
  indicator_nonneg (fun _ _ => norm_nonneg _) _

private theorem high_integrable (n : ℕ) : Integrable (highWeight n) := by
  apply IntegrableOn.integrable_indicator _ (high_meas n)
  exact ((rowCF_cont n).norm.continuousOn.integrableOn_Icc (a := -π) (b := π)).mono_set (fun x hx => abs_le.mp hx.2)

private theorem whole_diff_bound {n : ℕ} (hσ : 0 < stdDev n) (s : ℝ) :
    ‖window (row n) (center n) (stdDev n) s - gaussian s‖ ≤
      ‖innerCF n s - gaussian s‖ + highWeight n (s/stdDev n) := by
  rw [window_eq]
  by_cases hb : s ∈ Ioc (-π*stdDev n) (π*stdDev n)
  · rw [indicator_of_mem hb]
    by_cases hi : s ∈ innerBand n
    · rw [innerCF,indicator_of_mem hi]
      exact le_add_of_nonneg_right (high_nonneg ..)
    · have hL : ¬(n:ℝ)*|s/stdDev n| ≤ 16*π := fun h => hi ⟨h,hb⟩
      have hh : s/stdDev n ∈ highRegion n := ⟨(lt_of_not_ge hL).le,
        abs_le.mpr ⟨(le_div_iff₀ hσ).2 hb.1.le,(div_le_iff₀ hσ).2 hb.2⟩⟩
      rw [innerCF,indicator_of_notMem hi,zero_sub,norm_neg,highWeight,indicator_of_mem hh]
      apply (norm_sub_le _ _).trans_eq
      rw [centeredCF,norm_mul,kernel_norm,mul_one,add_comm]
  · have hi : s ∉ innerBand n := fun h => hb h.2
    rw [indicator_of_notMem hb,innerCF,indicator_of_notMem hi]
    exact le_add_of_nonneg_right (high_nonneg ..)

theorem fourier_l1_of_pointwise (hpoint : ∀ s, Tendsto (fun n => centeredCF n s) atTop (𝓝 (gaussian s))) :
    Tendsto (fun n => ∫ s, ‖window (row n) (center n) (stdDev n) s - gaussian s‖) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => ∫ s, highWeight n (s/stdDev n)) atTop (𝓝 0) := by
    have hident (n : ℕ) : (∫ s, highWeight n (s/stdDev n)) = stdDev n * ∫ t in highRegion n, ‖rowCF n t‖ := by
      rw [Measure.integral_comp_div, abs_of_nonneg (show 0 ≤ stdDev n from sqrt_nonneg _),smul_eq_mul,highWeight, integral_indicator (high_meas n)]
    simp_rw [hident]
    exact scaled_high_integral_tendsto
  have h := (inner_diff_tendsto hpoint).add hh
  rw [add_zero] at h
  apply squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_ge_atTop 32, stdDev_atTop.eventually_gt_atTop 0] with n hn hσ
  have hi := majorant_integrable.mono' (inner_diff_meas n) (Eventually.of_forall fun s => by simpa using inner_diff_bound hn s)
  have hu := (high_integrable n).comp_div hσ.ne'
  rw [← integral_add hi hu]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.add hu) (.of_forall (whole_diff_bound hσ))

end A186860Fourier

namespace A186860Pointwise
open Finset Filter Real
open scoped Topology

/-- A telescoping bound for products of numbers in the closed unit disk. -/
theorem prod_error (n : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ j < n, ‖f j‖ ≤ 1) (hg : ∀ j < n, ‖g j‖ ≤ 1) :
    ‖(∏ j ∈ range n, f j) - (∏ j ∈ range n, g j)‖ ≤ ∑ j ∈ range n, ‖f j-g j‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf' : ∀ j<n, ‖f j‖ ≤ 1 := fun j hj => hf j (by omega)
    have hg' : ∀ j<n, ‖g j‖ ≤ 1 := fun j hj => hg j (by omega)
    have hpg : ‖∏ j ∈ range n, g j‖ ≤ 1 := by
      rw [Complex.norm_prod]; exact prod_le_one (fun _ _ => norm_nonneg _) (fun i hi => hg' i (mem_range.mp hi))
    rw [prod_range_succ,prod_range_succ,sum_range_succ]
    rw [show (∏ j ∈ range n, f j)*f n - (∏ j ∈ range n, g j)*g n =
      ((∏ j ∈ range n, f j)-(∏ j ∈ range n, g j))*f n + (∏ j ∈ range n, g j)*(f n-g n) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hf n (Nat.lt_succ_self n))).trans (ih hf' hg')) (mul_le_of_le_one_left (norm_nonneg _) hpg)

/-- A quantitative small-argument Taylor expansion on the imaginary axis. -/
theorem expI_taylor (u : ℝ) (hu : |u|≤1) :
    ‖Complex.exp (Complex.I*u) - (1 + Complex.I*u - u^2/2)‖ ≤ |u|^3 * Real.exp 1 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I*u) 3
  have hseries : (∑ m ∈ range 3, (Complex.I*(u:ℂ))^m/(m.factorial:ℂ)) = 1+Complex.I*u-u^2/2 := by
    norm_num [sum_range_succ,mul_pow,Complex.I_sq,Nat.factorial]; ring
  rw [hseries,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (by positivity))

end A186860Pointwise
namespace A186860Moments
open Real Filter Asymptotics
open scoped Topology Asymptotics

theorem cubic_error_tendsto (s : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * ((n:ℝ)*|s| / stdDev n)^3) atTop (𝓝 0) := by
  have hratio : Tendsto (sigmaScale / stdDev) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (stdDev_atTop.eventually_gt_atTop 0 |>.mono fun _ h => h.ne')).mp
      stdDev_equiv.symm
  have hconst : Tendsto (fun n : ℕ => (sqrt 54 * |s|)^3 / sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hh := hconst.mul (hratio.pow 3)
  simp only [one_pow, zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1, stdDev_atTop.eventually_gt_atTop 0] with n hn hσ
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hroot : 0 < sqrt n := Real.sqrt_pos.2 hn'
  have h54 : 0 < sqrt (54:ℝ) := by positivity
  have hN := Real.sq_sqrt hn'.le
  have hs : sigmaScale n = (n:ℝ)*sqrt n / sqrt 54 := by
    rw [sigmaScale, Real.sqrt_div (by positivity), show (n:ℝ)^3 = (n:ℝ)^2*n by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hn'.le]
  change ((sqrt 54 * |s|)^3 / sqrt n) * (sigmaScale n / stdDev n)^3 = _
  rw [hs]
  field_simp [hσ.ne', h54.ne', hroot.ne']
  ring_nf
  rw [hN]
end A186860Moments
namespace A186860Pointwise
open A186860Fourier A186860Moments A186860Inversion OMA.S_oeis_a186860 Finset Real

noncomputable def mass (j : ℕ) : ℝ := ((j:ℝ)+1)*((j:ℝ)+2)/2
noncomputable def mu (j : ℕ) : ℝ := 2*j/3
noncomputable def var (j : ℕ) : ℝ := (j:ℝ)*(j+3)/18
noncomputable def prob (j r : ℕ) : ℝ := ((r:ℝ)+1)/mass j

lemma mass_pos (j : ℕ) : 0 < mass j := by unfold mass; positivity

lemma raw_moments (j : ℕ) :
    (∑ r ∈ range (j+1), ((r:ℝ)+1)) = mass j ∧
    (∑ r ∈ range (j+1), ((r:ℝ)+1)*r) = ((j:ℝ)+1)*(j+2)*j/3 ∧
    (∑ r ∈ range (j+1), ((r:ℝ)+1)*(r:ℝ)^2) = ((j:ℝ)+1)*(j+2)*j*(3*j+1)/12 := by
  induction j with
  | zero => norm_num [mass]
  | succ j ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [sum_range_succ,sum_range_succ (fun r : ℕ => ((r:ℝ)+1)*r),sum_range_succ (fun r : ℕ => ((r:ℝ)+1)*(r:ℝ)^2),a,b,c]
    unfold mass; push_cast
    constructor
    · ring
    constructor <;> ring

lemma prob_moments (j : ℕ) :
    (∑ r ∈ range (j+1), prob j r) = 1 ∧
    (∑ r ∈ range (j+1), prob j r * (r-mu j)) = 0 ∧
    (∑ r ∈ range (j+1), prob j r * (r-mu j)^2) = var j := by
  obtain ⟨a,b,c⟩ := raw_moments j
  have h0 := (mass_pos j).ne'
  have h1 : (∑ r ∈ range (j+1), prob j r) = 1 := by simp only [prob,←sum_div,a,div_self h0]
  have h2 : (∑ r ∈ range (j+1), prob j r * r) = mu j := by
    simp only [prob,div_mul_eq_mul_div,←sum_div,b,mu,mass]; field_simp
  have h3 : (∑ r ∈ range (j+1), prob j r * (r:ℝ)^2) = var j + (mu j)^2 := by
    simp only [prob,div_mul_eq_mul_div,←sum_div,c,mu,mass,var]; field_simp; ring
  refine ⟨h1, ?_, ?_⟩
  · simp only [mul_sub,sum_sub_distrib,←sum_mul,h1,h2,one_mul,sub_self]
  · have term (r : ℕ) : prob j r * (r-mu j)^2 = prob j r*(r:ℝ)^2 - (prob j r*r)*(2*mu j)+prob j r*(mu j)^2 := by ring
    simp_rw [term]; rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_mul,h1,h2,h3]; ring

/-- A centered factor as a finite characteristic function. -/
noncomputable def cf (j : ℕ) (t : ℝ) : ℂ := ∑ r ∈ range (j+1), (prob j r : ℂ)*unitPoint ((r-mu j)*t)

lemma cf_factor (j : ℕ) (t : ℝ) : cf j t = factorCF j t * kernel (mu j) t := by
  have hm : ((mass j):ℂ) = weights j 1 := by rw [weights_one]; unfold mass; push_cast; rfl
  have ph (r : ℕ) : unitPoint ((r-mu j)*t) = unitPoint t ^ r * kernel (mu j) t := by
    rw [unitPoint_pow]; unfold unitPoint kernel; rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold cf factorCF weights
  simp only [ph,prob,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,hm]
  unfold weights
  rw [Finset.sum_div,Finset.sum_mul]
  apply sum_congr rfl; intro r _; ring

lemma cf_norm (j : ℕ) (t : ℝ) : ‖cf j t‖ ≤ 1 := by
  rw [cf_factor,norm_mul,kernel_norm,mul_one]; exact factorCF_norm_le_one j t

lemma centeredTaylor (j : ℕ) (t : ℝ) :
    (∑ r ∈ range (j+1), (prob j r : ℂ)*(1+Complex.I*(((r:ℝ)-mu j)*t)-(((r:ℝ)-mu j)*t)^2/2)) =
       1-(var j:ℂ)*t^2/2 := by
  obtain ⟨h0,h1,h2⟩ := prob_moments j
  have a := congrArg ((↑) : ℝ → ℂ) h0; have b := congrArg ((↑) : ℝ → ℂ) h1; have c := congrArg ((↑) : ℝ → ℂ) h2
  push_cast at a b c ⊢
  have hj (r : ℕ) : (prob j r : ℂ)*(1+Complex.I*((r-(mu j:ℂ))*t)-((r-(mu j:ℂ))*t)^2/2) =
    (prob j r : ℂ)+((prob j r : ℂ)*(r-mu j))*(Complex.I*t)-((prob j r : ℂ)*(r-mu j)^2)*(t^2/2) := by ring
  simp_rw [hj]; rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,a,b,c]; ring

end A186860Pointwise
namespace A186860Pointwise
open A186860Fourier A186860Moments A186860Inversion OMA.S_oeis_a186860 Finset Real

lemma cf_quadratic_error (j : ℕ) (t : ℝ) (ht : (j:ℝ)*|t| ≤ 1) :
    ‖cf j t - (1-(var j:ℂ)*t^2/2)‖ ≤ ((j:ℝ)*|t|)^3 * Real.exp 1 := by
  rw [← centeredTaylor,cf,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have oneTerm (r : ℕ) (hr : r ∈ range (j+1)) :
      let u := ((r:ℝ)-mu j)*t
      ‖(prob j r:ℂ)*unitPoint u - (prob j r:ℂ)*(1+Complex.I*u-u^2/2)‖ ≤
        prob j r * (((j:ℝ)*|t|)^3*Real.exp 1) := by
    dsimp only
    have hrj : (r:ℝ) ≤ j := by exact_mod_cast (show r≤j by simpa using mem_range.mp hr)
    have hdist : |(r:ℝ)-mu j| ≤ j := by rw [abs_le]; unfold mu; constructor <;> linarith [show (0:ℝ) ≤ r by positivity]
    have hu : |((r:ℝ)-mu j)*t| ≤ j*|t| := by rw [abs_mul]; gcongr
    have hw : 0 ≤ prob j r := by unfold prob; positivity [mass_pos j]
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
    apply mul_le_mul_of_nonneg_left _ hw
    exact (expI_taylor _ (hu.trans ht)).trans (by gcongr)
  calc
    _ ≤ ∑ r ∈ range (j+1), prob j r * (((j:ℝ)*|t|)^3*Real.exp 1) := by
      apply sum_le_sum; intro r hr; simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast] using oneTerm r hr
    _ = _ := by rw [←sum_mul,(prob_moments j).1,one_mul]

noncomputable def gaussFactor (j : ℕ) (t : ℝ) : ℂ := (Real.exp (-(var j*t^2/2)) : ℝ)

lemma var_le_sq (j : ℕ) : var j ≤ (j:ℝ)^2 := by
  cases j with
  | zero => norm_num [var]
  | succ j => unfold var; push_cast; nlinarith [sq_nonneg (j:ℝ), show (0:ℝ) ≤ j by positivity]

lemma gaussian_quadratic_error (j : ℕ) (t : ℝ) (ht : (j:ℝ)*|t| ≤ 1) :
    ‖gaussFactor j t - (1-(var j:ℂ)*t^2/2)‖ ≤ ((j:ℝ)*|t|)^3 := by
  let q := var j*t^2/2
  let M := (j:ℝ)*|t|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hM1 : M ≤ 1 := ht
  have hq : 0 ≤ q := by dsimp [q,var]; positivity
  have H : q ≤ M^2 := by
    dsimp [q,M]; rw [mul_pow,sq_abs]; nlinarith [mul_le_mul_of_nonneg_right (var_le_sq j) (sq_nonneg t)]
  have hq1 : q ≤ 1 := H.trans (by nlinarith [mul_nonneg hM (sub_nonneg.mpr hM1)])
  have htay := Complex.norm_exp_sub_one_sub_id_le (x:=(-(q:ℝ):ℂ)) (by simpa [Complex.norm_real,abs_of_nonneg hq] using hq1)
  have h1 : gaussFactor j t - (1-(var j:ℂ)*t^2/2) = Complex.exp (-(q:ℝ):ℂ)-1-(-(q:ℝ):ℂ) := by
    unfold gaussFactor; rw [Complex.ofReal_exp]; dsimp [q]; push_cast; ring
  rw [h1]
  refine htay.trans ?_
  have hn : ‖(-(q:ℝ):ℂ)‖ = q := by simp [Complex.norm_real,abs_of_nonneg hq]
  rw [hn]
  calc
    q^2 ≤ (M^2)^2 := by gcongr
    _ ≤ M^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (pow_nonneg hM 3)]

lemma cf_gaussian_error (j : ℕ) (t : ℝ) (ht : (j:ℝ)*|t| ≤ 1) :
    ‖cf j t - gaussFactor j t‖ ≤ (Real.exp 1+1)*((j:ℝ)*|t|)^3 := by
  calc
    _ ≤ ‖cf j t - (1-(var j:ℂ)*t^2/2)‖ + ‖(1-(var j:ℂ)*t^2/2)-gaussFactor j t‖ := by simpa only [dist_eq_norm] using dist_triangle (cf j t) (1-(var j:ℂ)*t^2/2) (gaussFactor j t)
    _ = ‖cf j t - (1-(var j:ℂ)*t^2/2)‖ + ‖gaussFactor j t-(1-(var j:ℂ)*t^2/2)‖ := by rw [norm_sub_rev (gaussFactor j t)]
    _ ≤ _ := by nlinarith [cf_quadratic_error j t ht, gaussian_quadratic_error j t ht]

end A186860Pointwise
namespace A186860Pointwise
open A186860Fourier A186860Moments A186860Inversion OMA.S_oeis_a186860 Finset Real Filter
open scoped Topology

lemma center_succ (n : ℕ) : center (n+1) = center n + mu n := by unfold center mu; push_cast; ring

lemma centered_product (n : ℕ) (t : ℝ) : ∏ j ∈ range n, cf j t = rowCF n t * kernel (center n) t := by
  induction n with
  | zero => simp [rowCF,kernel,center]
  | succ n ih =>
    rw [prod_range_succ,ih,cf_factor,rowCF_succ,center_succ]
    have h : kernel (center n + mu n) t = kernel (center n) t * kernel (mu n) t := by
      unfold kernel; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h]; ring

noncomputable def varSum (n : ℕ) : ℝ := (n:ℝ)*(n-1)*(n+4)/54
lemma varSum_succ (n : ℕ) : varSum (n+1) = varSum n + var n := by unfold varSum var; push_cast; ring

lemma gauss_product (n : ℕ) (t : ℝ) : ∏ j ∈ range n, gaussFactor j t = (Real.exp (-(varSum n*t^2/2)) : ℝ) := by
  induction n with
  | zero => simp [varSum]
  | succ n ih =>
    rw [prod_range_succ,ih,gaussFactor,← Complex.ofReal_mul, ← Real.exp_add,varSum_succ]
    congr 2; ring

lemma gaussFactor_norm (j : ℕ) (t : ℝ) : ‖gaussFactor j t‖ ≤ 1 := by
  rw [gaussFactor,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
  apply neg_nonpos.mpr
  unfold var; positivity

lemma centeredCF_err (n : ℕ) (s : ℝ) (hσ : 0 < stdDev n) (ht : (n:ℝ)*|s/stdDev n| ≤ 1) :
    ‖centeredCF n s - gaussian s‖ ≤ (Real.exp 1+1) * ((n:ℝ)*((n:ℝ)*|s/stdDev n|)^3) := by
  let t := s/stdDev n
  have hg : (∏ j ∈ range n, gaussFactor j t) = gaussian s := by
    rw [gauss_product,gaussian]
    have hv : varSum n = (stdDev n)^2 := by
      have hp : 0 < varSum n := Real.sqrt_pos.mp hσ
      exact (Real.sq_sqrt hp.le).symm
    rw [hv]; congr 2; dsimp [t]; field_simp
  rw [centeredCF,← centered_product,← hg]
  apply (prod_error n (fun j => cf j t) (fun j => gaussFactor j t) (fun _ _ => cf_norm ..) (fun _ _ => gaussFactor_norm ..)).trans
  calc
    _ ≤ ∑ j ∈ range n, (Real.exp 1+1) * ((n:ℝ)*|t|)^3 := by
      apply sum_le_sum; intro j hj
      have hnj : (j:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hj).le
      have hlt := mul_le_mul_of_nonneg_right hnj (abs_nonneg t)
      exact (cf_gaussian_error j t (hlt.trans ht)).trans (by gcongr)
    _ = _ := by simp; dsimp [t]; ring

theorem pointwise_of_cubic
    (hcubic : ∀ s : ℝ, Tendsto (fun n : ℕ => (n:ℝ) * ((n:ℝ)*|s|/stdDev n)^3) atTop (𝓝 0))
    (s : ℝ) : Tendsto (fun n => centeredCF n s) atTop (𝓝 (gaussian s)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have h := (hcubic s).const_mul (Real.exp 1 + 1)
  rw [mul_zero] at h
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [(hcubic s).eventually_le_const (by norm_num : (0:ℝ)<1), eventually_ge_atTop 1, stdDev_atTop.eventually_gt_atTop 0] with n hsmall hn hσ
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hM : 0 ≤ (n:ℝ)*|s|/stdDev n := by positivity
  have hpow : ((n:ℝ)*|s|/stdDev n)^3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hnr (pow_nonneg hM 3)]
  have hl : (n:ℝ)*|s|/stdDev n ≤ 1 := by by_contra! hlt; nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < ((n:ℝ)*|s|/stdDev n)^2 + ((n:ℝ)*|s|/stdDev n)+1 by positivity)]
  have hq : (n:ℝ)*|s/stdDev n| = n*|s|/stdDev n := by rw [abs_div,abs_of_pos hσ,mul_div_assoc]
  simpa only [hq] using centeredCF_err n s hσ (hq ▸ hl)

end A186860Pointwise
namespace A186860Moments
open Filter Real OMA.S_oeis_a186860 A186860Inversion MeasureTheory
open scoped Topology

theorem from_fourier_l1
    (h : Tendsto (fun n => ∫ s, ‖window (row n) (center n) (stdDev n) s - gaussian s‖) atTop (𝓝 0)) :
    type_of% @OMA.S_oeis_a186860.main := by
  apply from_uniform
  intro ε he
  have hπ : 0 < 2*π := by positivity
  filter_upwards [h.eventually_lt_const (mul_pos he hπ), stdDev_atTop.eventually_gt_atTop 0] with n hn hσ k
  rw [row_real_mass]
  simpa only [A186860LocalLimit.gaussian, one_div_mul_eq_div] using
    (coefficient_gaussian_bound (row n) (center n) (stdDev n) hσ k).trans_lt ((div_lt_iff₀ hπ).2 hn)
end A186860Moments

theorem OMA.solution : type_of% @OMA.S_oeis_a186860.main :=
  A186860Moments.from_fourier_l1
    (A186860Fourier.fourier_l1_of_pointwise
      (A186860Pointwise.pointwise_of_cubic A186860Moments.cubic_error_tendsto))
