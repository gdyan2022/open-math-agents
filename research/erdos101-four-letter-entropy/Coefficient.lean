import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-! The numerical entropy estimate for the six allowed rank patterns on one
coordinate of a four-point line. Logarithms are natural. -/
namespace E101FourLetters
open Real

private theorem chord_at_third :
    (11/12 : ℝ) * log 2 ≤ binEntropy (1/3 : ℝ) := by
  have h : (2:ℝ)^19 ≤ 3^12 := by norm_num
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^19) h
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [Real.binEntropy, show ((1/3:ℝ))⁻¹=3 by norm_num,
    show (1-(1/3:ℝ))⁻¹=3/2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  norm_num at hlog ⊢
  linarith

theorem chord {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    (11/8 : ℝ) * min (s*log 4) ((1-s)*log 2) ≤ binEntropy s := by
  have hq : (1/3:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hfour : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  by_cases h : s ≤ 1/3
  · have hc := Real.strictConcave_binEntropy.concaveOn.2
      (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num) hq
      (show 0 ≤ 1-3*s by linarith) (show 0 ≤ 3*s by linarith)
      (show (1-3*s)+(3*s)=1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, binEntropy_zero] at hc
    rw [show 3*s*(1/3:ℝ)=s by ring] at hc
    have hk := mul_le_mul_of_nonneg_left chord_at_third (show 0 ≤ 3*s by linarith)
    have hm := min_le_left (s*log 4) ((1-s)*log 2)
    rw [hfour] at hm ⊢
    nlinarith
  · have hc := Real.strictConcave_binEntropy.concaveOn.2 hq
      (show (1:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (show 0 ≤ 3*(1-s)/2 by linarith) (show 0 ≤ (3*s-1)/2 by linarith)
      (show 3*(1-s)/2+(3*s-1)/2=1 by ring)
    simp only [smul_eq_mul, mul_one, binEntropy_one, mul_zero, add_zero] at hc
    rw [show 3*(1-s)/2*(1/3:ℝ)+(3*s-1)/2=s by ring] at hc
    have hk := mul_le_mul_of_nonneg_left chord_at_third (show 0 ≤ 3*(1-s)/2 by linarith)
    have hm := min_le_right (s*log 4) ((1-s)*log 2)
    nlinarith

/-- H is row entropy and J total entropy lost in the four column projections.
The hypotheses about the two masses come from the star and square counts. -/
theorem four_projections {s A B H J : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1)
    (massA : A ≤ s*log 4) (massB : B ≤ (1-s)*log 2)
    (chain : H = binEntropy s + A + B) (stars : J ≤ H+A) (squares : J ≤ H+B) :
    73*H ≤ 27*(4*H-J) := by
  have hmin := min_le_min massA massB
  have hm := chord h₀ h₁
  have mA := min_le_left A B
  have mB := min_le_right A B
  have hJ : J-H ≤ min A B := le_min (by linarith) (by linarith)
  linarith

#print axioms chord
#print axioms four_projections
end E101FourLetters
