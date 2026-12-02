import OMAStatements.S_mo_480537

/-!
Reduction of MathOverflow 480537 (Shiu-type short-interval bound for sum_{d^2 | n} d^theta)
into the sub-1/3 exponent regime (0 < theta < 1/3) and the upper exponent regime (1/3 <= theta < 1)
on the non-vacuous parameter triangle theta / 2 + alpha < 1.

Source: https://mathoverflow.net/questions/480537
Credit: @MBMMurad

Above H1 and H2 we prove unconditionally:
1. Nonnegativity (`f_nonneg`), lower bound `1 <= f theta n` for `1 <= n` (`one_le_f`), and
   monotonicity `f theta_1 n <= f theta_2 n` for `theta_1 <= theta_2` (`f_mono_theta`).
2. Exact evaluation `f theta n = 1` on all squarefree integers (`f_of_squarefree`), specializing
   to `f theta 1 = 1` and `f theta p = 1` for every prime `p` (`f_prime`), which simplifies the
   prime-harmonic exponential factor `exp(sum_{p <= x} f(p)/p)` to `exp(sum_{p <= x} 1/p)`
   (`sum_primes_f_div_eq`) and shows positivity of the Shiu right-hand side (`shiu_rhs_pos`).
3. Complete unconditional proof of the conjecture across the entire upper parameter region
   `1 <= theta / 2 + alpha` (`shiu_bound_of_one_le_exp`), since `2 <= x` implies
   `x <= x ^ (theta / 2 + alpha)`, making the short-interval condition `x ^ (theta / 2 + alpha) < y < x`
   empty.
-/

namespace OMA.R_mo_480537_R1

/-- `f θ n` is nonnegative for all `θ : ℝ` and `n : ℕ`. -/
private lemma f_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ OMA.S_mo_480537.f θ n := by
  unfold OMA.S_mo_480537.f
  exact Finset.sum_nonneg (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) θ)

/-- For every positive integer `n ≥ 1`, `1 ≤ f θ n` because `1 ^ 2 ∣ n` contributes `1 ^ θ = 1`. -/
private lemma one_le_f (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ OMA.S_mo_480537.f θ n := by
  unfold OMA.S_mo_480537.f
  have hmem : 1 ∈ n.divisors.filter (fun d => d ^ 2 ∣ n) := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd n, by omega⟩, by simp⟩
  have hle : ((1 : ℕ) : ℝ) ^ θ ≤ ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (d : ℝ) ^ θ :=
    Finset.single_le_sum (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) θ) hmem
  simpa using hle

/-- Monotonicity of `f θ n` in the exponent `θ`: if `θ₁ ≤ θ₂`, then `f θ₁ n ≤ f θ₂ n`. -/
private lemma f_mono_theta {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂) (n : ℕ) :
    OMA.S_mo_480537.f θ₁ n ≤ OMA.S_mo_480537.f θ₂ n := by
  unfold OMA.S_mo_480537.f
  refine Finset.sum_le_sum (fun d hd => ?_)
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hd_cast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  exact Real.rpow_le_rpow_of_exponent_le hd_cast hle

/-- For a squarefree natural number `n`, `1` is the unique divisor `d` with `d ^ 2 ∣ n`. -/
private lemma sq_divisors_eq_singleton_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    n.divisors.filter (fun d => d ^ 2 ∣ n) = {1} := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hd2⟩
    have hd_mul : d * d ∣ n := by simpa only [sq] using hd2
    exact Nat.isUnit_iff.mp (hsq d hd_mul)
  · rintro rfl
    exact ⟨⟨one_dvd n, hsq.ne_zero⟩, by simp⟩

/-- On every squarefree integer `n`, `f θ n = 1`. -/
private lemma f_of_squarefree (θ : ℝ) {n : ℕ} (hsq : Squarefree n) :
    OMA.S_mo_480537.f θ n = 1 := by
  unfold OMA.S_mo_480537.f
  rw [sq_divisors_eq_singleton_of_squarefree hsq]
  simp

/-- At `n = 1`, `f θ 1 = 1`. -/
private lemma f_one (θ : ℝ) : OMA.S_mo_480537.f θ 1 = 1 :=
  f_of_squarefree θ squarefree_one

/-- For every prime `p`, `f θ p = 1`. -/
private lemma f_prime (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    OMA.S_mo_480537.f θ p = 1 :=
  f_of_squarefree θ hp.prime.squarefree

/-- Simplification of the prime-sum inside Shiu's exponential factor using `f θ p = 1`. -/
private lemma sum_primes_f_div_eq (θ x : ℝ) :
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, OMA.S_mo_480537.f θ p / (p : ℝ) =
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [f_prime θ (Finset.mem_filter.mp hp).2]

/-- Positivity of the normalized Shiu majorant `(y / log x) * exp(∑_{p ≤ x} 1 / p)` for `x ≥ 2`
and `y > 0`. -/
private lemma shiu_rhs_pos {x y : ℝ} (hx : 2 ≤ x) (hy : 0 < y) :
    0 < (y / Real.log x) * Real.exp (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  exact mul_pos (div_pos hy hlog) (Real.exp_pos _)

/-- Unconditional verification of the Shiu bound across the entire upper parameter region
`1 ≤ θ / 2 + α`: for `x ≥ 2`, `x ≤ x ^ (θ / 2 + α)`, so no `y` satisfies both
`x ^ (θ / 2 + α) < y` and `y < x`. -/
private lemma shiu_bound_of_one_le_exp {θ α : ℝ} (hexp : 1 ≤ θ / 2 + α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x →
        ∑ n ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, OMA.S_mo_480537.f θ n ≤
          C * (y / Real.log x) *
            Real.exp (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, OMA.S_mo_480537.f θ p / p) := by
  refine ⟨1, one_pos, fun x y hx hy1 hy2 => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pow : x ≤ x ^ (θ / 2 + α) := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (θ / 2 + α) := Real.rpow_le_rpow_of_exponent_le hx1 hexp
  linarith

/-- Bidirectional equivalence between the original Shiu bound and the prime-simplified Shiu bound
on any fixed `(θ, α)`. -/
private lemma shiu_bound_iff_simplified (θ α : ℝ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x →
        ∑ n ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, OMA.S_mo_480537.f θ n ≤
          C * (y / Real.log x) *
            Real.exp (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, OMA.S_mo_480537.f θ p / p)) ↔
    (∃ C : ℝ, 0 < C ∧
      ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x →
        ∑ n ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, OMA.S_mo_480537.f θ n ≤
          C * (y / Real.log x) *
            Real.exp (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p)) := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, fun x y hx hy1 hy2 => ?_⟩
    rw [← sum_primes_f_div_eq θ x]
    exact hbound x y hx hy1 hy2
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, fun x y hx hy1 hy2 => ?_⟩
    rw [sum_primes_f_div_eq θ x]
    exact hbound x y hx hy1 hy2

/-- Subgoal 1: the Shiu short-interval bound in the lower exponent regime `0 < θ < 1 / 3` on the
non-vacuous parameter region `θ / 2 + α < 1` (with `f θ p` simplified to `1`). -/
def H1 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 / 3 → ∀ α : ℝ, 0 < α → θ / 2 + α < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x →
        ∑ n ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, OMA.S_mo_480537.f θ n ≤
          C * (y / Real.log x) *
            Real.exp (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p)

/-- Subgoal 2: the Shiu short-interval bound in the upper exponent regime `1 / 3 ≤ θ < 1` on the
non-vacuous parameter region `θ / 2 + α < 1` (with `f θ p` simplified to `1`). -/
def H2 : Prop :=
  ∀ θ : ℝ, 1 / 3 ≤ θ → θ < 1 → ∀ α : ℝ, 0 < α → θ / 2 + α < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x →
        ∑ n ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, OMA.S_mo_480537.f θ n ≤
          C * (y / Real.log x) *
            Real.exp (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_480537.main := by
  intro h1 h2 θ hθ0 hθ1 α hα0 _
  rcases le_or_gt 1 (θ / 2 + α) with hexp_ge | hexp_lt
  · exact shiu_bound_of_one_le_exp hexp_ge
  · rcases lt_or_ge θ (1 / 3) with hθ_lt | hθ_ge
    · exact (shiu_bound_iff_simplified θ α).mpr (h1 θ hθ0 hθ_lt α hα0 hexp_lt)
    · exact (shiu_bound_iff_simplified θ α).mpr (h2 θ hθ_ge hθ1 α hα0 hexp_lt)

end OMA.R_mo_480537_R1
