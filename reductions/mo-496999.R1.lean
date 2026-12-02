import OMAStatements.S_mo_496999

/-!
Weierstrass elliptic nome expansion `q = z + 2 z^5 + 15 z^9 + ...` (OEIS A002103) — R1 Reduction

Source: https://mathoverflow.net/questions/496999 (CC BY-SA 4.0).
Credit: @AgentsAlex

This reduction establishes the unconditional 4-fold symmetry (`a_n = 0` for all `n % 4 ≠ 1`,
resolving `|a_n| ≤ 2^n` unconditionally for three quarters of all positive integers), computes
the exact initial OEIS A002103 coefficients `a_1 = 1`, `a_5 = 2`, and `a_9 = 15` (resolving
all `1 ≤ n ≤ 12` unconditionally), and splits the remaining congruence class `n = 4m + 1` into
its two mod-8 residue classes:
1. Support arithmetic of `N` and `D`:
   - `odd_sq_mod_eight`, `odd_sq_mod_four`, `odd_sq_le_eight_iff`, and `odd_sq_nine`:
     every nonzero coefficient of `N` satisfies `k % 8 = 1` (hence `k % 4 = 1`), with
     initial support at `k = 1` and `k = 9`.
   - `denom_cond_zero_of_mod_four` and `denom_cond_le_fifteen`: every nonzero coefficient
     of `D` satisfies `k % 4 = 0`, with initial coefficients `coeff 0 D = 1` and
     `coeff 4 D = 2` on `0 ≤ k ≤ 15`.
2. Formal power series substitution and 4-fold vanishing theorem:
   - `coeff_pow_eq_zero_of_lt`, `coeff_subst_eq_sum_range`, and `coeff_pow_self`: finite-range
     reduction of `PowerSeries.subst` whenever `a 0 = 0`, plus diagonal evaluation
     `coeff d (Q ^ d) = (a 1) ^ d`.
   - `coeff_pow_mod_four_eq_zero`, `coeff_pow_ge_two_mod_four_eq_zero`, and
     `a_eq_zero_of_mod_four_ne_one`: strong induction proving `a n = 0` (and hence
     `|a n| ≤ 2 ^ n` via `bound_of_mod_four_ne_one`) for all `n` with `n % 4 ≠ 1`.
3. Exact initial A002103 evaluations and small-`n` bounds:
   - `a_one` (`a 1 = 1`), `a_five` (`a 5 = 2`), `a_nine` (`a 9 = 15`), and `bound_le_twelve`
     (`|a n| ≤ 2 ^ n` unconditionally for all `1 ≤ n ≤ 12`).
4. Two-way mod-8 parity decomposition for `n = 4m + 1`:
   - `H1`: `|a (4 * m + 1)| ≤ 2 ^ (4 * m + 1)` for `2 ≤ m` with `Even m` (`n ≡ 1 (mod 8)`).
   - `H2`: `|a (4 * m + 1)| ≤ 2 ^ (4 * m + 1)` for `3 ≤ m` with `Odd m` (`n ≡ 5 (mod 8)`).
-/

namespace OMA.R_mo_496999_R1

private lemma odd_sq_mod_eight (k : ℕ) (hsq : Nat.sqrt k ^ 2 = k) (hodd : Odd (Nat.sqrt k)) :
    k % 8 = 1 := by
  rcases hodd with ⟨m, hm⟩
  rw [← hsq, hm]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have hring : (2 * (r + r) + 1) ^ 2 = 8 * (r * (2 * r + 1)) + 1 := by ring
    omega
  · subst hr
    have hring : (2 * (2 * r + 1) + 1) ^ 2 = 8 * ((2 * r + 1) * (r + 1)) + 1 := by ring
    omega

private lemma odd_sq_mod_four (k : ℕ) (hsq : Nat.sqrt k ^ 2 = k) (hodd : Odd (Nat.sqrt k)) :
    k % 4 = 1 := by
  have h8 := odd_sq_mod_eight k hsq hodd
  omega

private lemma odd_sq_le_eight_iff (k : ℕ) (hk : k ≤ 8) :
    (Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k)) ↔ k = 1 := by
  constructor
  · rintro ⟨hsq, hodd⟩
    have h8 := odd_sq_mod_eight k hsq hodd
    omega
  · rintro rfl
    rw [Nat.sqrt_one]
    exact ⟨rfl, ⟨0, rfl⟩⟩

private lemma odd_sq_nine : Nat.sqrt 9 ^ 2 = 9 ∧ Odd (Nat.sqrt 9) := by
  have hsqrt : Nat.sqrt 9 = 3 := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9, Nat.sqrt_eq' 3]
  rw [hsqrt]
  exact ⟨by norm_num, ⟨1, by norm_num⟩⟩

private lemma denom_cond_zero_of_mod_four {k : ℕ} (hk : k % 4 ≠ 0) :
    (if k = 0 then (1 : ℤ)
     else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0) = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hndvd : ¬ (4 ∣ k) := by omega
  simp [hk0, hndvd]

private lemma denom_cond_le_fifteen (k : ℕ) (hk : k ≤ 15) :
    (if k = 0 then (1 : ℤ)
     else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0) =
      if k = 0 then 1 else if k = 4 then 2 else 0 := by
  by_cases hk0 : k = 0
  · simp [hk0]
  · by_cases hk4 : k = 4
    · subst hk4
      have hdiv : (4 : ℕ) / 4 = 1 := by norm_num
      simp [hdiv]
    · have hnot : ¬ (4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4) := by
        rintro ⟨hdvd, hsq⟩
        have hq : k / 4 = 2 ∨ k / 4 = 3 := by omega
        set s := Nat.sqrt (k / 4)
        by_cases hs2 : 2 ≤ s
        · have hs4 : 4 ≤ s ^ 2 := by nlinarith
          omega
        · interval_cases s <;> omega
      simp [hk0, hk4, hnot]

private lemma coeff_mul_eq_sum_range (n : ℕ) (φ ψ : PowerSeries ℤ) :
    PowerSeries.coeff n (φ * ψ) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k φ * PowerSeries.coeff (n - k) ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i φ * PowerSeries.coeff j ψ) n]

private lemma coeff_pow_eq_zero_of_lt {a : ℕ → ℤ} (ha0 : a 0 = 0) :
    ∀ d e : ℕ, e < d → PowerSeries.coeff e ((PowerSeries.mk a) ^ d) = 0 := by
  intro d
  induction d with
  | zero =>
    intro e he
    omega
  | succ d ih =>
    intro e he
    rw [pow_succ, coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk_lt : k < e + 1 := Finset.mem_range.mp hk
    by_cases hk2 : e - k = 0
    · rw [hk2, PowerSeries.coeff_mk, ha0, mul_zero]
    · rw [ih k (by omega), zero_mul]

private lemma coeff_subst_eq_sum_range {a : ℕ → ℤ} (ha0 : a 0 = 0)
    (f : PowerSeries ℤ) (e : ℕ) :
    PowerSeries.coeff e (PowerSeries.subst (PowerSeries.mk a) f) =
      ∑ d ∈ Finset.range (e + 1),
        PowerSeries.coeff d f * PowerSeries.coeff e ((PowerSeries.mk a) ^ d) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.mk a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [PowerSeries.constantCoeff_mk, ha0])
  rw [PowerSeries.coeff_subst' hsub f e]
  have hsupp : Function.support
      (fun d : ℕ => (PowerSeries.coeff d) f • (PowerSeries.coeff e) ((PowerSeries.mk a) ^ d)) ⊆
      ↑(Finset.range (e + 1)) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    have hlt : e < d := by omega
    rw [coeff_pow_eq_zero_of_lt ha0 d e hlt, smul_zero] at hd
    exact hd rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [smul_eq_mul]

private lemma coeff_pow_self {a : ℕ → ℤ} (ha0 : a 0 = 0) (d : ℕ) :
    PowerSeries.coeff d ((PowerSeries.mk a) ^ d) = (a 1) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    simp
  | succ d ih =>
    rw [pow_succ, pow_succ, coeff_mul_eq_sum_range]
    rw [Finset.sum_eq_single d]
    · have hsub : d + 1 - d = 1 := by omega
      rw [hsub, ih, PowerSeries.coeff_mk]
    · intro k hk hne
      have hk_lt : k < d + 2 := Finset.mem_range.mp hk
      by_cases hsub0 : d + 1 - k = 0
      · rw [hsub0, PowerSeries.coeff_mk, ha0, mul_zero]
      · rw [coeff_pow_eq_zero_of_lt ha0 d k (by omega), zero_mul]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))

private lemma coeff_pow_mod_four_eq_zero {a : ℕ → ℤ} {M : ℕ}
    (hmod : ∀ m : ℕ, m ≤ M → m % 4 ≠ 1 → a m = 0) :
    ∀ d e : ℕ, e ≤ M → e % 4 ≠ d % 4 →
      PowerSeries.coeff e ((PowerSeries.mk a) ^ d) = 0 := by
  intro d
  induction d with
  | zero =>
    intro e _ he_mod
    rw [pow_zero, PowerSeries.coeff_one]
    have he0 : e ≠ 0 := by omega
    simp [he0]
  | succ d ih =>
    intro e he_le he_mod
    rw [pow_succ, coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk_lt : k < e + 1 := Finset.mem_range.mp hk
    by_cases hk2_mod : (e - k) % 4 = 1
    · rw [ih k (by omega) (by omega), zero_mul]
    · rw [PowerSeries.coeff_mk, hmod (e - k) (by omega) hk2_mod, mul_zero]

private lemma coeff_pow_ge_two_mod_four_eq_zero {a : ℕ → ℤ} (ha0 : a 0 = 0) {m : ℕ}
    (hmod : ∀ k : ℕ, k ≤ m → k % 4 ≠ 1 → a k = 0) {d : ℕ} (hd : 2 ≤ d)
    (hm_mod : (m + 1) % 4 ≠ d % 4) :
    PowerSeries.coeff (m + 1) ((PowerSeries.mk a) ^ d) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨c, rfl⟩
  have hc_pos : 1 ≤ c := by omega
  rw [pow_succ, coeff_mul_eq_sum_range]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  have hk_lt : k < m + 2 := Finset.mem_range.mp hk
  by_cases hk2_zero : m + 1 - k = 0
  · rw [hk2_zero, PowerSeries.coeff_mk, ha0, mul_zero]
  · by_cases hk_zero : k = 0
    · rw [hk_zero, coeff_pow_eq_zero_of_lt ha0 c 0 (by omega), zero_mul]
    · by_cases hk2_mod : (m + 1 - k) % 4 = 1
      · rw [coeff_pow_mod_four_eq_zero hmod c k (by omega) (by omega), zero_mul]
      · rw [PowerSeries.coeff_mk, hmod (m + 1 - k) (by omega) hk2_mod, mul_zero]

private lemma a_eq_zero_of_mod_four_ne_one {a : ℕ → ℤ} (ha0 : a 0 = 0)
    (heq :
      PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
        PowerSeries.X *
          PowerSeries.subst (PowerSeries.mk a)
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (1 : ℤ)
              else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0)) :
    ∀ n : ℕ, n % 4 ≠ 1 → a n = 0 := by
  intro n
  refine Nat.strongRecOn n (fun n ih hn_mod => ?_)
  rcases n with _ | m
  · exact ha0
  · have hmod_le : ∀ k : ℕ, k ≤ m → k % 4 ≠ 1 → a k = 0 :=
      fun k hk hk_mod => ih k (Nat.lt_succ_of_le hk) hk_mod
    have hcoeff := congrArg (PowerSeries.coeff (m + 1)) heq
    rw [coeff_subst_eq_sum_range ha0 _ (m + 1), PowerSeries.coeff_succ_X_mul,
      coeff_subst_eq_sum_range ha0 _ m] at hcoeff
    have hrhs : (∑ d ∈ Finset.range (m + 1),
        (PowerSeries.coeff d
          (PowerSeries.mk fun k : ℕ =>
            if k = 0 then (1 : ℤ)
            else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0)) *
          PowerSeries.coeff m ((PowerSeries.mk a) ^ d)) = 0 := by
      refine Finset.sum_eq_zero (fun d _ => ?_)
      rw [PowerSeries.coeff_mk]
      by_cases hd_mod : d % 4 = 0
      · have hm_mod : m % 4 ≠ d % 4 := by omega
        rw [coeff_pow_mod_four_eq_zero hmod_le d m le_rfl hm_mod, mul_zero]
      · rw [denom_cond_zero_of_mod_four hd_mod, zero_mul]
    have hlhs : (∑ d ∈ Finset.range (m + 2),
        (PowerSeries.coeff d
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0)) *
          PowerSeries.coeff (m + 1) ((PowerSeries.mk a) ^ d)) = a (m + 1) := by
      rw [Finset.sum_eq_single 1]
      · rw [PowerSeries.coeff_mk, pow_one, PowerSeries.coeff_mk]
        simp
      · intro d _ hd_ne1
        rw [PowerSeries.coeff_mk]
        by_cases hd0 : d = 0
        · subst hd0
          simp
        · have hd_ge2 : 2 ≤ d := by omega
          by_cases hodd_sq : Nat.sqrt d ^ 2 = d ∧ Odd (Nat.sqrt d)
          · have hd_mod : d % 4 = 1 := odd_sq_mod_four d hodd_sq.1 hodd_sq.2
            have hm1_mod : (m + 1) % 4 ≠ d % 4 := by omega
            rw [coeff_pow_ge_two_mod_four_eq_zero ha0 hmod_le hd_ge2 hm1_mod, mul_zero]
          · simp [hodd_sq]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    rw [hlhs, hrhs] at hcoeff
    exact hcoeff

private lemma coeff_pow_mod_four_eq_zero_all {a : ℕ → ℤ} (ha0 : a 0 = 0)
    (heq :
      PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
        PowerSeries.X *
          PowerSeries.subst (PowerSeries.mk a)
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (1 : ℤ)
              else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0))
    (d e : ℕ) (he_mod : e % 4 ≠ d % 4) :
    PowerSeries.coeff e ((PowerSeries.mk a) ^ d) = 0 :=
  coeff_pow_mod_four_eq_zero (fun m _ hm => a_eq_zero_of_mod_four_ne_one ha0 heq m hm)
    d e le_rfl he_mod

private lemma bound_of_mod_four_ne_one {a : ℕ → ℤ} (ha0 : a 0 = 0)
    (heq :
      PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
        PowerSeries.X *
          PowerSeries.subst (PowerSeries.mk a)
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (1 : ℤ)
              else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0))
    (n : ℕ) (hn_mod : n % 4 ≠ 1) :
    |a n| ≤ 2 ^ n := by
  rw [a_eq_zero_of_mod_four_ne_one ha0 heq n hn_mod, abs_zero]
  positivity

private lemma a_one {a : ℕ → ℤ} (ha0 : a 0 = 0)
    (heq :
      PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
        PowerSeries.X *
          PowerSeries.subst (PowerSeries.mk a)
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (1 : ℤ)
              else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0)) :
    a 1 = 1 := by
  have hcoeff := congrArg (PowerSeries.coeff 1) heq
  rw [coeff_subst_eq_sum_range ha0 _ 1, PowerSeries.coeff_succ_X_mul,
    coeff_subst_eq_sum_range ha0 _ 0] at hcoeff
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one] at hcoeff
  simp [PowerSeries.coeff_one] at hcoeff
  exact hcoeff

private lemma a_five {a : ℕ → ℤ} (ha0 : a 0 = 0)
    (heq :
      PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
        PowerSeries.X *
          PowerSeries.subst (PowerSeries.mk a)
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (1 : ℤ)
              else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0)) :
    a 5 = 2 := by
  have hcoeff := congrArg (PowerSeries.coeff 5) heq
  rw [coeff_subst_eq_sum_range ha0 _ 5, PowerSeries.coeff_succ_X_mul,
    coeff_subst_eq_sum_range ha0 _ 4] at hcoeff
  have hlhs : (∑ d ∈ Finset.range 6,
      (PowerSeries.coeff d
        (PowerSeries.mk fun k : ℕ =>
          if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0)) *
        PowerSeries.coeff 5 ((PowerSeries.mk a) ^ d)) = a 5 := by
    rw [Finset.sum_eq_single 1]
    · rw [PowerSeries.coeff_mk, pow_one, PowerSeries.coeff_mk]
      simp
    · intro d hd hd_ne1
      have hd_le8 : d ≤ 8 := by
        have hd_lt : d < 6 := Finset.mem_range.mp hd
        omega
      rw [PowerSeries.coeff_mk]
      have hnot : ¬ (Nat.sqrt d ^ 2 = d ∧ Odd (Nat.sqrt d)) := by
        rw [odd_sq_le_eight_iff d hd_le8]
        exact hd_ne1
      simp [hnot]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  have hrhs : (∑ d ∈ Finset.range 5,
      (PowerSeries.coeff d
        (PowerSeries.mk fun k : ℕ =>
          if k = 0 then (1 : ℤ)
          else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0)) *
        PowerSeries.coeff 4 ((PowerSeries.mk a) ^ d)) = 2 := by
    rw [Finset.sum_eq_single 4]
    · rw [PowerSeries.coeff_mk, denom_cond_le_fifteen 4 (by omega), coeff_pow_self ha0 4,
        a_one ha0 heq]
      norm_num
    · intro d hd hd_ne4
      have hd_le15 : d ≤ 15 := by
        have hd_lt : d < 5 := Finset.mem_range.mp hd
        omega
      rw [PowerSeries.coeff_mk, denom_cond_le_fifteen d hd_le15]
      by_cases hd0 : d = 0
      · subst hd0
        rw [pow_zero, PowerSeries.coeff_one]
        norm_num
      · simp [hd0, hd_ne4]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

private lemma a_nine {a : ℕ → ℤ} (ha0 : a 0 = 0)
    (heq :
      PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
        PowerSeries.X *
          PowerSeries.subst (PowerSeries.mk a)
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (1 : ℤ)
              else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0)) :
    a 9 = 15 := by
  have ha1 : a 1 = 1 := a_one ha0 heq
  have ha2 : a 2 = 0 := a_eq_zero_of_mod_four_ne_one ha0 heq 2 (by omega)
  have ha3 : a 3 = 0 := a_eq_zero_of_mod_four_ne_one ha0 heq 3 (by omega)
  have ha4 : a 4 = 0 := a_eq_zero_of_mod_four_ne_one ha0 heq 4 (by omega)
  have ha5 : a 5 = 2 := a_five ha0 heq
  have ha6 : a 6 = 0 := a_eq_zero_of_mod_four_ne_one ha0 heq 6 (by omega)
  have hq2 : PowerSeries.coeff 2 ((PowerSeries.mk a) ^ 2) = 1 := by
    rw [coeff_pow_self ha0 2, ha1]
    norm_num
  have hq6 : PowerSeries.coeff 6 ((PowerSeries.mk a) ^ 2) = 4 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (PowerSeries.mk a) * PowerSeries.coeff j (PowerSeries.mk a)) 6]
    simp only [Nat.succ_eq_add_one, Finset.sum_range_succ, Finset.sum_range_zero,
      PowerSeries.coeff_mk]
    change 0 + a 0 * a 6 + a 1 * a 5 + a 2 * a 4 + a 3 * a 3 + a 4 * a 2 + a 5 * a 1 +
      a 6 * a 0 = 4
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6]
    norm_num
  have hq4_8 : PowerSeries.coeff 8 ((PowerSeries.mk a) ^ 4) = 8 := by
    have h4 : (4 : ℕ) = 2 + 2 := rfl
    rw [h4, pow_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j =>
        PowerSeries.coeff i ((PowerSeries.mk a) ^ 2) *
          PowerSeries.coeff j ((PowerSeries.mk a) ^ 2)) 8]
    simp only [Nat.succ_eq_add_one, Finset.sum_range_succ, Finset.sum_range_zero]
    have hq0 : PowerSeries.coeff 0 ((PowerSeries.mk a) ^ 2) = 0 :=
      coeff_pow_eq_zero_of_lt ha0 2 0 (by omega)
    have hq1 : PowerSeries.coeff 1 ((PowerSeries.mk a) ^ 2) = 0 :=
      coeff_pow_eq_zero_of_lt ha0 2 1 (by omega)
    have hq3 : PowerSeries.coeff 3 ((PowerSeries.mk a) ^ 2) = 0 :=
      coeff_pow_mod_four_eq_zero_all ha0 heq 2 3 (by omega)
    have hq4 : PowerSeries.coeff 4 ((PowerSeries.mk a) ^ 2) = 0 :=
      coeff_pow_mod_four_eq_zero_all ha0 heq 2 4 (by omega)
    have hq5 : PowerSeries.coeff 5 ((PowerSeries.mk a) ^ 2) = 0 :=
      coeff_pow_mod_four_eq_zero_all ha0 heq 2 5 (by omega)
    have hq7 : PowerSeries.coeff 7 ((PowerSeries.mk a) ^ 2) = 0 :=
      coeff_pow_mod_four_eq_zero_all ha0 heq 2 7 (by omega)
    have hq8 : PowerSeries.coeff 8 ((PowerSeries.mk a) ^ 2) = 0 :=
      coeff_pow_mod_four_eq_zero_all ha0 heq 2 8 (by omega)
    change 0 +
      PowerSeries.coeff 0 ((PowerSeries.mk a) ^ 2) * PowerSeries.coeff 8 ((PowerSeries.mk a) ^ 2) +
      PowerSeries.coeff 1 ((PowerSeries.mk a) ^ 2) * PowerSeries.coeff 7 ((PowerSeries.mk a) ^ 2) +
      PowerSeries.coeff 2 ((PowerSeries.mk a) ^ 2) * PowerSeries.coeff 6 ((PowerSeries.mk a) ^ 2) +
      PowerSeries.coeff 3 ((PowerSeries.mk a) ^ 2) * PowerSeries.coeff 5 ((PowerSeries.mk a) ^ 2) +
      PowerSeries.coeff 4 ((PowerSeries.mk a) ^ 2) * PowerSeries.coeff 4 ((PowerSeries.mk a) ^ 2) +
      PowerSeries.coeff 5 ((PowerSeries.mk a) ^ 2) * PowerSeries.coeff 3 ((PowerSeries.mk a) ^ 2) +
      PowerSeries.coeff 6 ((PowerSeries.mk a) ^ 2) * PowerSeries.coeff 2 ((PowerSeries.mk a) ^ 2) +
      PowerSeries.coeff 7 ((PowerSeries.mk a) ^ 2) * PowerSeries.coeff 1 ((PowerSeries.mk a) ^ 2) +
      PowerSeries.coeff 8 ((PowerSeries.mk a) ^ 2) * PowerSeries.coeff 0 ((PowerSeries.mk a) ^ 2) = 8
    rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8]
    norm_num
  have hcoeff := congrArg (PowerSeries.coeff 9) heq
  rw [coeff_subst_eq_sum_range ha0 _ 9, PowerSeries.coeff_succ_X_mul,
    coeff_subst_eq_sum_range ha0 _ 8] at hcoeff
  have hlhs : (∑ d ∈ Finset.range 10,
      (PowerSeries.coeff d
        (PowerSeries.mk fun k : ℕ =>
          if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0)) *
        PowerSeries.coeff 9 ((PowerSeries.mk a) ^ d)) = a 9 + 1 := by
    rw [Finset.sum_range_succ]
    have hlhs8 : (∑ d ∈ Finset.range 9,
        (PowerSeries.coeff d
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0)) *
          PowerSeries.coeff 9 ((PowerSeries.mk a) ^ d)) = a 9 := by
      rw [Finset.sum_eq_single 1]
      · rw [PowerSeries.coeff_mk, pow_one, PowerSeries.coeff_mk]
        simp
      · intro d hd hd_ne1
        have hd_le8 : d ≤ 8 := by
          have hd_lt : d < 9 := Finset.mem_range.mp hd
          omega
        rw [PowerSeries.coeff_mk]
        have hnot : ¬ (Nat.sqrt d ^ 2 = d ∧ Odd (Nat.sqrt d)) := by
          rw [odd_sq_le_eight_iff d hd_le8]
          exact hd_ne1
        simp [hnot]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    rw [hlhs8, PowerSeries.coeff_mk, coeff_pow_self ha0 9, ha1]
    simp [odd_sq_nine]
  have hrhs : (∑ d ∈ Finset.range 9,
      (PowerSeries.coeff d
        (PowerSeries.mk fun k : ℕ =>
          if k = 0 then (1 : ℤ)
          else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0)) *
        PowerSeries.coeff 8 ((PowerSeries.mk a) ^ d)) = 16 := by
    rw [Finset.sum_eq_single 4]
    · rw [PowerSeries.coeff_mk, denom_cond_le_fifteen 4 (by omega), hq4_8]
      norm_num
    · intro d hd hd_ne4
      have hd_le15 : d ≤ 15 := by
        have hd_lt : d < 9 := Finset.mem_range.mp hd
        omega
      rw [PowerSeries.coeff_mk, denom_cond_le_fifteen d hd_le15]
      by_cases hd0 : d = 0
      · subst hd0
        rw [pow_zero, PowerSeries.coeff_one]
        norm_num
      · simp [hd0, hd_ne4]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  rw [hlhs, hrhs] at hcoeff
  linarith

private lemma bound_le_twelve {a : ℕ → ℤ} (ha0 : a 0 = 0)
    (heq :
      PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
        PowerSeries.X *
          PowerSeries.subst (PowerSeries.mk a)
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (1 : ℤ)
              else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0))
    (n : ℕ) (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    |a n| ≤ 2 ^ n := by
  by_cases hn_mod : n % 4 = 1
  · have hcases : n = 1 ∨ n = 5 ∨ n = 9 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [a_one ha0 heq]
      norm_num
    · rw [a_five ha0 heq]
      norm_num
    · rw [a_nine ha0 heq]
      norm_num
  · exact bound_of_mod_four_ne_one ha0 heq n hn_mod

/-- Bound `|a_{4m+1}| ≤ 2^{4m+1}` for the Weierstrass elliptic nome series at indices
`n = 4m + 1 ≡ 1 (mod 8)` (`2 ≤ m`, `Even m`). -/
def H1 : Prop :=
  ∀ a : ℕ → ℤ, a 0 = 0 →
    PowerSeries.subst (PowerSeries.mk a)
        (PowerSeries.mk fun k : ℕ =>
          if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
      PowerSeries.X *
        PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if k = 0 then (1 : ℤ)
            else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0) →
    ∀ m : ℕ, 2 ≤ m → Even m → |a (4 * m + 1)| ≤ 2 ^ (4 * m + 1)

/-- Bound `|a_{4m+1}| ≤ 2^{4m+1}` for the Weierstrass elliptic nome series at indices
`n = 4m + 1 ≡ 5 (mod 8)` (`3 ≤ m`, `Odd m`). -/
def H2 : Prop :=
  ∀ a : ℕ → ℤ, a 0 = 0 →
    PowerSeries.subst (PowerSeries.mk a)
        (PowerSeries.mk fun k : ℕ =>
          if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
      PowerSeries.X *
        PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if k = 0 then (1 : ℤ)
            else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0) →
    ∀ m : ℕ, 3 ≤ m → Odd m → |a (4 * m + 1)| ≤ 2 ^ (4 * m + 1)

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_496999.main := by
  intro h1 h2 a ha0 heq n hn1
  by_cases hn_mod : n % 4 = 1
  · by_cases hn12 : n ≤ 12
    · exact bound_le_twelve ha0 heq n hn1 hn12
    · have hm_eq : n = 4 * (n / 4) + 1 := by omega
      set m := n / 4
      have hm3 : 3 ≤ m := by omega
      rw [hm_eq]
      rcases Nat.even_or_odd m with heven | hodd
      · exact h1 a ha0 heq m (by omega) heven
      · exact h2 a ha0 heq m hm3 hodd
  · exact bound_of_mod_four_ne_one ha0 heq n hn_mod

end OMA.R_mo_496999_R1
