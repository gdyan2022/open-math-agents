import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Four-letter words and the bound for ordered arrays, using only Mathlib. -/

/- The numerical entropy estimate for the six allowed rank patterns on one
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

/- The one-coordinate collision graph of four ordered letters is K₄,₂.
Each edge contributes a homogeneous binary entropy. The concavity of binary
entropy gives a four-cycle bound and monotonicity, which gives a star bound.
The two covers overlap on opposite sides of the graph. -/

namespace E101Collision
open Real

noncomputable def loss (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a+b)

theorem loss_scale (t a b : ℝ) : loss (t*a) (t*b) = t*loss a b := by
  simp only [loss, ← mul_add, negMulLog_mul]
  ring

private theorem loss_compl (s : ℝ) : loss s (1-s) = binEntropy s := by
  rw [loss, binEntropy_eq_negMulLog_add_negMulLog_one_sub, show s+(1-s)=1 by ring]
  simp

private theorem cancel_scale (t x : ℝ) (ht : t ≠ 0) : t*(x/t)=x := by
  field_simp

theorem loss_ratio {a b : ℝ} (h : a+b ≠ 0) :
    loss a b = (a+b)*binEntropy (a/(a+b)) := by
  rw [← loss_compl, ← loss_scale, cancel_scale _ _ h]
  rw [mul_sub, mul_one, cancel_scale _ _ h, show a+b-a=b by ring]

private theorem weighted_binary {u v A B : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 < A+B) :
    A*binEntropy u + B*binEntropy v ≤ (A+B)*binEntropy ((A*u+B*v)/(A+B)) := by
  have h := (concaveOn_iff_div.mp strictConcave_binEntropy.concaveOn).2 hu hv hA hB hT
  simp only [smul_eq_mul] at h
  rw [show A/(A+B)*u+B/(A+B)*v = (A*u+B*v)/(A+B) by ring,
      show A/(A+B)*binEntropy u + B/(A+B)*binEntropy v =
        (A*binEntropy u+B*binEntropy v)/(A+B) by ring] at h
  exact ((div_le_iff₀ hT).mp h).trans_eq (mul_comm _ _)

/-- Merging two pairs can only increase their total collision loss. -/
theorem loss_superadd {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : loss a b + loss c d ≤ loss (a+c) (b+d) := by
  by_cases hab : a+b = 0
  · obtain rfl : a=0 := by linarith
    obtain rfl : b=0 := by linarith
    simp [loss]
  by_cases hcd : c+d = 0
  · obtain rfl : c=0 := by linarith
    obtain rfl : d=0 := by linarith
    simp [loss]
  have h₁ : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  have h₂ : 0 < c+d := lt_of_le_of_ne (add_nonneg hc hd) (Ne.symm hcd)
  have h₃ : 0 < (a+c)+(b+d) := by linarith
  have u : a/(a+b) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg ha h₁.le, (div_le_one h₁).2 (by linarith)⟩
  have v : c/(c+d) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hc h₂.le, (div_le_one h₂).2 (by linarith)⟩
  have h := weighted_binary u v h₁.le h₂.le (add_pos h₁ h₂)
  rw [cancel_scale _ _ hab, cancel_scale _ _ hcd] at h
  rw [loss_ratio hab, loss_ratio hcd, loss_ratio h₃.ne',
      show a+c+(b+d) = (a+b)+(c+d) by ring]
  exact h

theorem loss_mono_add {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    loss a b ≤ loss a (b+t) := by
  simpa [loss] using loss_superadd ha hb (le_refl (0 : ℝ)) ht

/-- The scalar form of supermodularity for the entropy of overlapping subsets. -/
theorem overlap {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    negMulLog (a+b+t) + negMulLog t ≤ negMulLog (a+t) + negMulLog (b+t) := by
  have h := loss_mono_add ha ht hb
  simp only [loss, add_comm, add_left_comm] at h ⊢
  linarith only [h]

noncomputable def four (a b c d : ℝ) : ℝ :=
  negMulLog a + negMulLog b + negMulLog c + negMulLog d - negMulLog (a+b+c+d)

noncomputable def six (a b c d y z : ℝ) : ℝ :=
  negMulLog a + negMulLog b + negMulLog c + negMulLog d +
    negMulLog y + negMulLog z - negMulLog (a+b+c+d+y+z)

noncomputable def star (a b c d y : ℝ) : ℝ := loss a y + loss b y + loss c y + loss d y

theorem star_bound {a b c d y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hy : 0 ≤ y) :
    star a b c d y ≤ negMulLog a + negMulLog b + negMulLog c + negMulLog d +
      negMulLog y - negMulLog (a+b+c+d+y) := by
  have b_edge := loss_mono_add hb hy ha
  have c_edge := loss_mono_add hc hy (add_nonneg ha hb)
  have d_edge := loss_mono_add hd hy (add_nonneg (add_nonneg ha hb) hc)
  simp only [star, loss, add_comm, add_left_comm, add_assoc] at b_edge c_edge d_edge ⊢
  linarith only [b_edge, c_edge, d_edge]

/-- The two matchings of a four-cycle distinguish every vertex. -/
theorem cycle_bound {a b y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    loss a y + loss a z + loss b y + loss b z ≤ four a b y z := by
  have h := loss_superadd ha hy hz hb
  simp only [four, loss, add_comm, add_left_comm, add_assoc] at h ⊢
  linarith only [h]

/-- Simultaneous two-star and two-cycle bounds for the eight collisions. -/
theorem collision_bound {a b c d y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    star a b c d y + star a b c d z ≤ six a b c d y z + min (four a b c d) (loss y z) := by
  rcases le_total (four a b c d) (loss y z) with left | right
  · rw [min_eq_left left]
    have Sy := star_bound ha hb hc hd hy
    have Sz := star_bound ha hb hc hd hz
    have O := overlap hy hz (add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd)
    simp only [six, four, add_comm, add_left_comm, add_assoc] at Sy Sz O ⊢
    linarith only [Sy, Sz, O]
  · rw [min_eq_right right]
    have A := cycle_bound ha hb hy hz
    have C := cycle_bound hc hd hy hz
    have O := overlap (add_nonneg ha hb) (add_nonneg hc hd) (add_nonneg hy hz)
    simp only [six, four, star, loss, add_comm, add_left_comm, add_assoc] at A C O ⊢
    linarith only [A, C, O]

end E101Collision

#print axioms E101Collision.collision_bound

/- The four actual coordinate projections have entropies adding to four
times the row entropy minus the eight collision losses. -/

namespace E101Collision
open Real

theorem loss_le_log_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    loss a b ≤ (a+b)*log 2 := by
  by_cases h : a+b=0
  · obtain rfl : a=0 := by linarith
    obtain rfl : b=0 := by linarith
    simp [loss]
  rw [loss_ratio h]
  exact mul_le_mul_of_nonneg_left binEntropy_le_log_two (add_nonneg ha hb)

theorem four_le_log_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    four a b c d ≤ (a+b+c+d)*log 4 := by
  have h₁ := loss_le_log_two ha hb
  have h₂ := loss_le_log_two hc hd
  have h₃ := loss_le_log_two (add_nonneg ha hb) (add_nonneg hc hd)
  have hfour : log 4 = 2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  rw [hfour]
  simp only [loss, four, add_comm, add_left_comm, add_assoc] at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃]

/-- The sum of the four letter entropies of a six-row distribution. -/
noncomputable def projectionSum (a b c d y z : ℝ) : ℝ :=
  four (a+y) b c (d+z) + four a (b+y) (c+z) d +
  four a (b+z) (c+y) d + four (a+z) b c (d+y)

theorem projection_identity (a b c d y z : ℝ) :
    projectionSum a b c d y z = 4*six a b c d y z - (star a b c d y + star a b c d z) := by
  simp only [projectionSum, six, four, star, loss, add_comm, add_left_comm, add_assoc]
  ring

/-- The dimension-free local estimate, stated for the actual projection entropies. -/
theorem one_row {a b c d y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hy : 0 ≤ y) (hz : 0 ≤ z) (total : a+b+c+d+y+z=1) :
    73*six a b c d y z ≤ 27*projectionSum a b c d y z := by
  let s := a+b+c+d
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ht : y+z = 1-s := by dsimp [s]; linarith
  have hs' : s ≤ 1 := by linarith
  have sizes := loss_le_log_two hy hz
  rw [ht] at sizes
  have mix : loss s (y+z) = binEntropy s := by
    have norm : s+(y+z)=1 := by linarith
    rw [loss_ratio (show s+(y+z) ≠ 0 by linarith), norm, div_one, one_mul]
  have chain : six a b c d y z = binEntropy s + four a b c d + loss y z := by
    rw [← mix]
    simp only [s, six, four, loss, add_comm, add_left_comm, add_assoc]
    ring
  have bound := collision_bound ha hb hc hd hy hz
  have hstars := bound.trans (add_le_add_right (min_le_left (four a b c d) (loss y z)) _)
  have hcycles := bound.trans (add_le_add_right (min_le_right (four a b c d) (loss y z)) _)
  rw [projection_identity]
  exact E101FourLetters.four_projections hs hs' (four_le_log_four ha hb hc hd) sizes chain
    hstars hcycles

end E101Collision

#print axioms E101Collision.one_row

namespace E101Lift
open Real Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def entropy (p : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

/-- The finite Gibbs inequality, permitting zero weight on either side. -/
theorem gibbs {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ps : ∑ i, p i = 1) (qs : ∑ i, q i = 1) (hs : ∀ i, 0 < p i → 0 < q i) :
    entropy p + ∑ i, p i * log (q i) ≤ 0 := by
  have one (i : ι) : negMulLog (p i) + p i * log (q i) ≤ q i - p i := by
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi, hq i]
    have qi := hs i hi
    have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos qi hi)) hi.le
    simp only [Real.log_div qi.ne' hi.ne', sub_mul, div_mul_cancel₀ _ hi.ne', one_mul] at h
    unfold negMulLog
    linarith
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => one i)
  simpa only [entropy, sum_add_distrib, sum_sub_distrib, ps, qs, sub_self] using h

/-- A finite alphabet of bins with capacities w. -/
theorem log_budget {p w : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (ps : ∑ i, p i = 1) (ws : 0 < ∑ i, w i) (hs : ∀ i, 0 < p i → 0 < w i) :
    entropy p + ∑ i, p i * log (w i) ≤ log (∑ i, w i) := by
  let Z := ∑ i, w i
  have qsum : ∑ i, w i / Z = 1 := by rw [← Finset.sum_div]; exact div_self ws.ne'
  have h := gibbs hp (fun i => div_nonneg (hw i) ws.le) ps qsum
    (fun i hi => div_pos (hs i hi) ws)
  have term (i : ι) : p i * log (w i / Z) = p i * log (w i) - p i * log Z := by
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    rw [log_div (hs i hi).ne' ws.ne', mul_sub]
  change entropy p + ∑ i, p i * log (w i / Z) ≤ 0 at h
  simp_rw [term] at h
  rw [sum_sub_distrib, ← sum_mul, ps, one_mul] at h
  dsimp only [Z] at h
  linarith

noncomputable def marginal [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) (v : κ) :=
  ∑ i, if f i = v then p i else 0

theorem marginal_weight [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) (a : κ → ℝ) :
    ∑ v, marginal f p v * a v = ∑ i, p i * a (f i) := by
  simp only [marginal, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  simp [ite_mul]

#print axioms log_budget
#print axioms marginal_weight
end E101Lift

namespace E101RankRows
open Real E101Collision

/-- Rows 0 through 3 are constant, row 4 is increasing, and row 5 decreasing. -/
def letter (j : Fin 4) (r : Fin 6) : Fin 4 :=
  if h : r.val < 4 then ⟨r.val, h⟩ else if r.val=4 then j else Fin.rev j

private theorem sum_four (f : Fin 4 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem sum_six (f : Fin 6 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- A six-row law and its four genuine pushforward distributions. -/
theorem entropy_projections (p : Fin 6 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) :
    73*E101Lift.entropy p ≤ 27*∑ j, E101Lift.entropy (E101Lift.marginal (letter j) p) := by
  rw [sum_six] at total
  have row : six (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) = E101Lift.entropy p := by
    rw [six, total, negMulLog_one, sub_zero, E101Lift.entropy, sum_six]
  have cols : projectionSum (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) =
      ∑ j, E101Lift.entropy (E101Lift.marginal (letter j) p) := by
    have h₀ : (p 0+p 4)+p 1+p 2+(p 3+p 5)=1 := by linarith
    have h₁ : p 0+(p 1+p 4)+(p 2+p 5)+p 3=1 := by linarith
    have h₂ : p 0+(p 1+p 5)+(p 2+p 4)+p 3=1 := by linarith
    have h₃ : (p 0+p 5)+p 1+p 2+(p 3+p 4)=1 := by linarith
    simp only [projectionSum, four, h₀, h₁, h₂, h₃, negMulLog_one, sub_zero,
      E101Lift.entropy, E101Lift.marginal, sum_four, sum_six]
    simp (disch := decide) only [if_pos, if_neg, add_zero, zero_add]
  rw [← row, ← cols]
  exact one_row (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) total

end E101RankRows

#print axioms E101RankRows.entropy_projections

namespace E101Count
open Finset Real E101Lift E101RankRows

private theorem normalized_entropy {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (X : 0 < ∑ i, x i) :
    entropy (fun i => x i / ∑ r, x r) + ∑ i, (x i / ∑ r, x r) * log (x i)
      = log (∑ r, x r) := by
  let Z := ∑ i, x i
  have hs : ∑ i, x i / Z = 1 := by rw [← sum_div]; exact div_self X.ne'
  have one (i : ι) :
      negMulLog (x i / Z) + (x i / Z) * log (x i) = x i / Z * log Z := by
    rcases (hx i).eq_or_lt with hi|hi
    · simp [← hi]
    rw [negMulLog, log_div hi.ne' X.ne']
    ring
  change (∑ i, negMulLog (x i / Z)) + ∑ i, x i / Z * log (x i) = log Z
  rw [← sum_add_distrib]
  simp_rw [one]
  rw [← sum_mul, hs, one_mul]

/-- The logarithmic counting estimate across one new coordinate. Each x is
the number of continuations of a row. Each w is the size of a column slice. -/
theorem row_step (x : Fin 6 → ℝ) (w : Fin 4 → Fin 4 → ℝ)
    (hx : ∀ r, 0 ≤ x r) (hw : ∀ j v, 0 ≤ w j v) (X : 0 < ∑ r, x r)
    (W : ∀ j, 0 < ∑ v, w j v)
    (support : ∀ r, 0 < x r → ∀ j, 0 < w j (letter j r))
    (step : ∀ r, 0 < x r → 73*log (x r) ≤ 27*∑ j, log (w j (letter j r))) :
    73*log (∑ r, x r) ≤ 27*∑ j, log (∑ v, w j v) := by
  let Z := ∑ r, x r
  let p := fun r => x r / Z
  have hp (r) : 0 ≤ p r := div_nonneg (hx r) X.le
  have ps : ∑ r, p r = 1 := by dsimp [p,Z]; rw [← sum_div, div_self X.ne']
  have loc := entropy_projections p hp ps
  have mix := normalized_entropy x hx X
  change entropy p + ∑ r, p r * log (x r) = log Z at mix
  have weights (r) :
      73*(p r * log (x r)) ≤ 27*∑ j, p r * log (w j (letter j r)) := by
    rcases (hx r).eq_or_lt with h|h
    · have hz : p r = 0 := by simp [p, ← h]
      simp [hz]
    have a := mul_le_mul_of_nonneg_left (step r h) (hp r)
    rw [← mul_sum]
    linarith
  have wi := sum_le_sum (fun r (_ : r ∈ univ) => weights r)
  rw [← mul_sum, ← mul_sum, Finset.sum_comm (f:=fun r j => p r * log (w j (letter j r)))] at wi
  let q := fun j => marginal (letter j) p
  have qpos (j v) : 0 ≤ q j v := by
    apply sum_nonneg
    intro r _
    split <;> simp_all only [le_refl]
  have qs (j) : ∑ v, q j v = 1 := by
    simpa only [mul_one] using (marginal_weight (letter j) p (fun _ => 1)).trans (by simpa using ps)
  have qsupp (j v) (h : 0 < q j v) : 0 < w j v := by
    by_contra! bad
    have zero : q j v = 0 := by
      apply sum_eq_zero
      intro r _
      split
      · rename_i eq
        rcases (hx r).eq_or_lt with h|h
        · simp [p, ← h]
        exact False.elim ((not_lt_of_ge bad) (eq ▸ support r h j))
      · rfl
    linarith
  have budgets (j) := log_budget (qpos j) (hw j) (qs j) (W j) (qsupp j)
  have all := sum_le_sum (fun j (_ : j ∈ univ) => budgets j)
  rw [sum_add_distrib] at all
  have renameSum (j) : ∑ v, q j v * log (w j v) = ∑ r, p r * log (w j (letter j r)) :=
    marginal_weight (letter j) p (fun v => log (w j v))
  simp_rw [renameSum] at all
  change 73*entropy p ≤ 27*∑ j, entropy (q j) at loc
  change 73*log Z ≤ _
  linarith

#print axioms row_step
end E101Count

/- A word of row modes encodes the four columns of an array. Separating the
first mode partitions all such words into six disjoint sets, while each
column set is partitioned into four disjoint sets by the first letter. -/

namespace E101Words
open E101RankRows Real Finset

abbrev Word (d : ℕ) := Fin d → Fin 4
abbrev Modes (d : ℕ) := Fin d → Fin 6
def col {d : ℕ} (j : Fin 4) (r : Modes d) : Word d := fun i => letter j (r i)

def arrays {d : ℕ} (P : Fin 4 → Finset (Word d)) : Finset (Modes d) :=
  univ.filter fun r => ∀ j, col j r ∈ P j

@[simp] theorem mem_arrays {d} {P : Fin 4 → Finset (Word d)} {r : Modes d} :
    r ∈ arrays P ↔ ∀ j, col j r ∈ P j := by simp [arrays]

private theorem column_nonempty {d} {P : Fin 4 → Finset (Word d)}
    (h : (arrays P).Nonempty) (j : Fin 4) : (P j).Nonempty := by
  obtain ⟨r, hr⟩ := h
  exact ⟨col j r, mem_arrays.mp hr j⟩

private def slice {d k} (S : Finset (Fin (d+1) → Fin k)) (v : Fin k) :
    Finset (Fin d → Fin k) := univ.filter fun t => Fin.cons v t ∈ S

@[simp] private theorem mem_slice {d k} {S : Finset (Fin (d+1) → Fin k)}
    {v : Fin k} {t : Fin d → Fin k} : t ∈ slice S v ↔ Fin.cons v t ∈ S := by simp [slice]

private theorem sum_slice {d k} (S : Finset (Fin (d+1) → Fin k)) :
    ∑ v, (slice S v).card = S.card := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => Fin k)
  let f := fun u : Fin (d+1) → Fin k => if u ∈ S then 1 else (0 : ℕ)
  calc
    ∑ v, (slice S v).card = ∑ v : Fin k, ∑ t : Fin d → Fin k, f (Fin.cons v t) := by
      simp only [slice, f, Finset.sum_boole, Nat.cast_id]
    _ = ∑ p : Fin k × (Fin d → Fin k), f (e p) := by
      rw [Fintype.sum_prod_type (fun p : Fin k × (Fin d → Fin k) => f (e p))]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro t _
      rfl
    _ = ∑ u, f u := e.sum_comp f
    _ = S.card := by
      have h : univ.filter (fun u => u ∈ S) = S := by ext; simp
      simp only [f, Finset.sum_boole, Nat.cast_id, h]

private theorem col_cons {d} (j : Fin 4) (r : Fin 6) (t : Modes d) :
    col j (Fin.cons r t) = Fin.cons (letter j r) (col j t) := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [col]

private theorem slice_arrays {d} (P : Fin 4 → Finset (Word (d+1))) (r : Fin 6) :
    slice (arrays P) r = arrays (fun j => slice (P j) (letter j r)) := by
  ext t
  simp only [mem_slice, mem_arrays, col_cons]

/-- The log bound for four different sets of words. Positive arrays force
each of the four column sets to be nonempty. -/
theorem log_count (d : ℕ) (P : Fin 4 → Finset (Word d)) (h : 0 < (arrays P).card) :
    73*log (arrays P).card ≤ 27*∑ j, log (P j).card := by
  induction d with
  | zero =>
    have one : (arrays P).card = 1 :=
      Nat.le_antisymm (card_le_one_of_subsingleton _) h
    have ones (j : Fin 4) : (P j).card = 1 :=
      Nat.le_antisymm (card_le_one_of_subsingleton _)
        (card_pos.mpr (column_nonempty (card_pos.mp h) j))
    simp [one, ones]
  | succ d ih =>
    let F := fun (r : Fin 6) (j : Fin 4) => slice (P j) (letter j r)
    let x := fun r : Fin 6 => ((arrays (F r)).card : ℝ)
    let w := fun (j v : Fin 4) => ((slice (P j) v).card : ℝ)
    have sx : ∑ r, x r = ((arrays P).card : ℝ) := by
      have hsum := sum_slice (arrays P)
      simp_rw [slice_arrays] at hsum
      dsimp only [x, F]
      exact_mod_cast hsum
    have sw (j : Fin 4) : ∑ v, w j v = ((P j).card : ℝ) := by
      dsimp only [w]
      exact_mod_cast sum_slice (P j)
    have X : 0 < ∑ r, x r := by rw [sx]; exact_mod_cast h
    have W (j : Fin 4) : 0 < ∑ v, w j v := by
      rw [sw]
      exact_mod_cast card_pos.mpr (column_nonempty (card_pos.mp h) j)
    have active (r : Fin 6) (hr : 0 < x r) : 0 < (arrays (F r)).card := by
      dsimp only [x] at hr
      exact_mod_cast hr
    have supp (r : Fin 6) (hr : 0 < x r) (j : Fin 4) : 0 < w j (letter j r) := by
      change 0 < ((F r j).card : ℝ)
      exact_mod_cast card_pos.mpr (column_nonempty (card_pos.mp (active r hr)) j)
    have next (r : Fin 6) (hr : 0 < x r) :
        73*log (x r) ≤ 27*∑ j, log (w j (letter j r)) :=
      ih (F r) (active r hr)
    have bound := E101Count.row_step x w (fun _ => Nat.cast_nonneg _)
      (fun _ _ => Nat.cast_nonneg _) X W supp next
    simpa only [sx, sw] using bound

/-- The integer-power form covers empty arrays and empty input sets. -/
theorem card_power (d : ℕ) (P : Fin 4 → Finset (Word d)) :
    (arrays P).card^73 ≤ ∏ j, (P j).card^27 := by
  by_cases h : (arrays P).card=0
  · simp [h]
  have pos : 0 < (arrays P).card := Nat.pos_of_ne_zero h
  have pp (j : Fin 4) : 0 < ((P j).card : ℝ) := by
    exact_mod_cast card_pos.mpr (column_nonempty (card_pos.mp pos) j)
  have ap : 0 < ((arrays P).card : ℝ) := by exact_mod_cast pos
  have logp : log (((arrays P).card : ℝ)^73) ≤ log (∏ j, ((P j).card : ℝ)^27) := by
    rw [Real.log_pow, Real.log_prod (fun j _ => pow_ne_zero _ (pp j).ne')]
    simp_rw [Real.log_pow]
    rw [← Finset.mul_sum]
    exact log_count d P pos
  have bound := (Real.log_le_log_iff (pow_pos ap _)
    (Finset.prod_pos fun j _ => pow_pos (pp j) _)).mp logp
  exact_mod_cast bound

/-- A single set at all four positions gives exponent 108/73. -/
theorem same_set (d : ℕ) (S : Finset (Word d)) :
    ((arrays (fun _ => S)).card : ℝ) ≤ (S.card : ℝ)^((108:ℝ)/73) := by
  by_cases h : (arrays (fun _ => S)).card=0
  · rw [h, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have a := Nat.pos_of_ne_zero h
  have ap : 0 < ((arrays (fun _ => S)).card : ℝ) := by exact_mod_cast a
  have sp : 0 < (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (column_nonempty (card_pos.mp a) 0)
  have hl := log_count d (fun _ => S) a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hl
  apply (Real.log_le_log_iff ap (Real.rpow_pos_of_pos sp _)).mp
  rw [Real.log_rpow sp]
  linarith

end E101Words

#print axioms E101Words.card_power
#print axioms E101Words.same_set

namespace E101Words
open Finset E101RankRows

/-- Four ordered columns whose coordinate rows all belong to the six modes. -/
def tuples {d} (P : Fin 4 → Finset (Word d)) : Finset (Fin 4 → Word d) :=
  (arrays P).image fun r j => col j r

theorem mem_tuples {d} {P : Fin 4 → Finset (Word d)} {V : Fin 4 → Word d} :
    V ∈ tuples P ↔ (∀ j, V j ∈ P j) ∧ (∀ i, ∃ r, ∀ j, V j i = letter j r) := by
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    exact ⟨mem_arrays.mp hr, fun i => ⟨r i, fun _ => rfl⟩⟩
  · rintro ⟨hV, hs⟩
    choose r hr using hs
    have h (j : Fin 4) : col j r = V j := funext fun i => (hr i j).symm
    exact Finset.mem_image.mpr ⟨r, mem_arrays.mpr (fun j => (h j).symm ▸ hV j), funext h⟩

private theorem separates : ∀ r s : Fin 6,
    letter 0 r = letter 0 s → letter 1 r = letter 1 s → r=s := by decide

theorem tuple_count {d} (P : Fin 4 → Finset (Word d)) : (tuples P).card = (arrays P).card := by
  apply Finset.card_image_of_injective
  intro r s h
  funext i
  exact separates (r i) (s i) (congrFun (congrFun h 0) i) (congrFun (congrFun h 1) i)

theorem tuples_power {d} (P : Fin 4 → Finset (Word d)) :
    (tuples P).card^73 ≤ ∏ j, (P j).card^27 := by
  rw [tuple_count]
  exact card_power d P

theorem same_tuples {d} (S : Finset (Word d)) :
    ((tuples (fun _ => S)).card : ℝ) ≤ (S.card : ℝ)^((108:ℝ)/73) := by
  rw [tuple_count]
  exact same_set d S

end E101Words

#print axioms E101Words.mem_tuples
#print axioms E101Words.same_tuples
