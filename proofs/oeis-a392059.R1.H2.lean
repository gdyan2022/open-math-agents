import OMAReductions.R_oeis_a392059_R1
import Mathlib

namespace OeisA392059H2

open scoped BigOperators
open OMA.S_oeis_a392059 OMA.R_oeis_a392059_R1

-- Piece 1: Iterated Forward Differences of Falling Factorials and Gaussian Norm

def fwdDiff (g : ℤ → GaussianInt) (x : ℤ) : GaussianInt :=
  g (x + 1) - g x

lemma dvd_fwdDiff {M : GaussianInt} {g : ℤ → GaussianInt} (h : ∀ x : ℤ, M ∣ g x) :
    ∀ x : ℤ, M ∣ fwdDiff g x :=
  fun x => dvd_sub (h (x + 1)) (h x)

lemma dvd_iterate_fwdDiff {M : GaussianInt} {g : ℤ → GaussianInt} (h : ∀ x : ℤ, M ∣ g x) :
    ∀ (t : ℕ) (x : ℤ), M ∣ (fwdDiff^[t] g) x
  | 0, x => h x
  | t + 1, x => by
    rw [Function.iterate_succ_apply']
    exact dvd_fwdDiff (dvd_iterate_fwdDiff h t) x

lemma fwdDiff_sub (f g : ℤ → GaussianInt) :
    fwdDiff (fun x => f x - g x) = fun x => fwdDiff f x - fwdDiff g x := by
  funext x; unfold fwdDiff; ring

lemma iterate_fwdDiff_sub (f g : ℤ → GaussianInt) :
    ∀ t : ℕ, fwdDiff^[t] (fun x => f x - g x) =
      fun x => (fwdDiff^[t] f) x - (fwdDiff^[t] g) x
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', iterate_fwdDiff_sub f g t, fwdDiff_sub]
    funext x
    simp only [Function.iterate_succ_apply']

lemma fwdDiff_const_mul (c : GaussianInt) (g : ℤ → GaussianInt) :
    fwdDiff (fun x => c * g x) = fun x => c * fwdDiff g x := by
  funext x; unfold fwdDiff; ring

lemma fwdDiff_falling (z₀ : GaussianInt) (k : ℕ) :
    fwdDiff (fun x : ℤ => falling (z₀ + (x : GaussianInt)) (k + 1)) =
      fun x : ℤ => ((k + 1 : ℕ) : GaussianInt) * falling (z₀ + (x : GaussianInt)) k := by
  funext x
  unfold fwdDiff falling
  have h1 : (∏ j ∈ Finset.range (k + 1),
      (z₀ + ((x + 1 : ℤ) : GaussianInt) - (j : GaussianInt))) =
      (∏ j ∈ Finset.range k, (z₀ + (x : GaussianInt) - (j : GaussianInt))) *
        (z₀ + (x : GaussianInt) + 1) := by
    rw [Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      push_cast; ring
    · push_cast; ring
  have h2 : (∏ j ∈ Finset.range (k + 1), (z₀ + (x : GaussianInt) - (j : GaussianInt))) =
      (∏ j ∈ Finset.range k, (z₀ + (x : GaussianInt) - (j : GaussianInt))) *
        (z₀ + (x : GaussianInt) - (k : GaussianInt)) :=
    Finset.prod_range_succ _ k
  dsimp only
  rw [h1, h2]
  push_cast
  ring

def riseProd (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => (j + 1) * riseProd (j + 1) t

lemma riseProd_pos : ∀ j t : ℕ, 0 < riseProd j t
  | _, 0 => Nat.one_pos
  | j, t + 1 => Nat.mul_pos (Nat.succ_pos j) (riseProd_pos (j + 1) t)

lemma riseProd_mul_factorial : ∀ j t : ℕ, riseProd j t * j.factorial = (j + t).factorial
  | j, 0 => by simp [riseProd]
  | j, t + 1 => by
    calc
      riseProd j (t + 1) * j.factorial
        = ((j + 1) * riseProd (j + 1) t) * j.factorial := rfl
      _ = riseProd (j + 1) t * ((j + 1) * j.factorial) := by ring
      _ = riseProd (j + 1) t * (j + 1).factorial := by rw [← Nat.factorial_succ]
      _ = (j + 1 + t).factorial := riseProd_mul_factorial (j + 1) t
      _ = (j + (t + 1)).factorial := by rw [show j + 1 + t = j + (t + 1) by omega]

lemma iterate_fwdDiff_falling (z₀ : GaussianInt) :
    ∀ (t j : ℕ), fwdDiff^[t] (fun x : ℤ => falling (z₀ + (x : GaussianInt)) (j + t)) =
      fun x : ℤ => (riseProd j t : GaussianInt) * falling (z₀ + (x : GaussianInt)) j
  | 0, j => by funext x; simp [riseProd]
  | t + 1, j => by
    rw [Function.iterate_succ_apply', show j + (t + 1) = (j + 1) + t by omega,
      iterate_fwdDiff_falling z₀ t (j + 1), fwdDiff_const_mul, fwdDiff_falling]
    funext x
    change (riseProd (j + 1) t : GaussianInt) *
        (((j + 1 : ℕ) : GaussianInt) * falling (z₀ + (x : GaussianInt)) j) =
      (((j + 1) * riseProd (j + 1) t : ℕ) : GaussianInt) * falling (z₀ + (x : GaussianInt)) j
    push_cast
    ring

def normZ (z : GaussianInt) : ℤ :=
  z.re ^ 2 + z.im ^ 2

lemma normZ_mul (w z : GaussianInt) : normZ (w * z) = normZ w * normZ z := by
  simp [normZ]
  ring

lemma normZ_prod {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    normZ (∏ i ∈ s, f i) = ∏ i ∈ s, normZ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normZ]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, normZ_mul, ih]

lemma norm_prod_dvd {n m : ℕ} (hper : IsPeriod n m) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    2 * j.factorial ^ 2 ∣ ∏ r ∈ Finset.range j, (r ^ 2 + m ^ 2) := by
  let M : GaussianInt := (n.factorial : GaussianInt) * (1 + imaginaryUnit)
  let f : ℤ → GaussianInt := fun x =>
    falling ((m : GaussianInt) * imaginaryUnit + (x : GaussianInt)) n
  let g : ℤ → GaussianInt := fun x => falling (0 + (x : GaussianInt)) n
  have hdvd0 : ∀ x : ℤ, M ∣ f x - g x := by
    intro x
    simpa [M, f, g, add_comm] using hper.2 x
  have hdvd_it := dvd_iterate_fwdDiff hdvd0 (n - j) 0
  rw [iterate_fwdDiff_sub] at hdvd_it
  dsimp only at hdvd_it
  have hsub : n = j + (n - j) := by omega
  have hf_it : (fwdDiff^[n - j] f) 0 =
      (riseProd j (n - j) : GaussianInt) * falling ((m : GaussianInt) * imaginaryUnit) j := by
    have hf_eq : f = fun x : ℤ =>
        falling ((m : GaussianInt) * imaginaryUnit + (x : GaussianInt)) (j + (n - j)) := by
      dsimp only [f]; rw [← hsub]
    rw [hf_eq, iterate_fwdDiff_falling ((m : GaussianInt) * imaginaryUnit) (n - j) j]
    simp
  have hg_it : (fwdDiff^[n - j] g) 0 = 0 := by
    have hg_eq : g = fun x : ℤ => falling (0 + (x : GaussianInt)) (j + (n - j)) := by
      dsimp only [g]; rw [← hsub]
    rw [hg_eq, iterate_fwdDiff_falling 0 (n - j) j]
    simp only [Int.cast_zero, add_zero]
    have hz : falling 0 j = 0 := by
      unfold falling
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hj1) (by simp)
    rw [hz, mul_zero]
  rw [hf_it, hg_it, sub_zero] at hdvd_it
  obtain ⟨q, hq⟩ := hdvd_it
  have hnorm := congrArg normZ hq
  rw [normZ_mul, normZ_mul] at hnorm
  have hnorm_M : normZ M =
      (riseProd j (n - j) : ℤ) ^ 2 * ((2 * j.factorial ^ 2 : ℕ) : ℤ) := by
    have hM1 : normZ M = (n.factorial : ℤ) ^ 2 * 2 := by
      dsimp only [M]
      rw [normZ_mul]
      have h1 : normZ (n.factorial : GaussianInt) = (n.factorial : ℤ) ^ 2 := by simp [normZ]
      have h2 : normZ (1 + imaginaryUnit) = 2 := by simp [normZ, imaginaryUnit]
      rw [h1, h2]
    have hfac : riseProd j (n - j) * j.factorial = n.factorial := by
      rw [riseProd_mul_factorial, ← hsub]
    rw [hM1, ← hfac]
    push_cast
    ring
  have hnorm_rhs : normZ (riseProd j (n - j) : GaussianInt) *
        normZ (falling ((m : GaussianInt) * imaginaryUnit) j) =
      (riseProd j (n - j) : ℤ) ^ 2 *
        ((∏ r ∈ Finset.range j, (r ^ 2 + m ^ 2) : ℕ) : ℤ) := by
    have hn1 : normZ (riseProd j (n - j) : GaussianInt) = (riseProd j (n - j) : ℤ) ^ 2 := by
      simp [normZ]
    have hn2 : normZ (falling ((m : GaussianInt) * imaginaryUnit) j) =
        ((∏ r ∈ Finset.range j, (r ^ 2 + m ^ 2) : ℕ) : ℤ) := by
      unfold falling
      rw [normZ_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [normZ, imaginaryUnit]
    rw [hn1, hn2]
  rw [hnorm_rhs, hnorm_M, mul_assoc] at hnorm
  have hR_ne : ((riseProd j (n - j) : ℤ) ^ 2) ≠ 0 := by
    have := riseProd_pos j (n - j)
    positivity
  have hcancel := mul_left_cancel₀ hR_ne hnorm
  have hdvdZ : ((2 * j.factorial ^ 2 : ℕ) : ℤ) ∣
      ((∏ r ∈ Finset.range j, (r ^ 2 + m ^ 2) : ℕ) : ℤ) := ⟨normZ q, hcancel⟩
  exact Int.ofNat_dvd.mp hdvdZ

-- Piece 2: Elementary p-adic Valuation Helpers

lemma padicValNat_le_of_dvd {p A B : ℕ} (hp : p ≠ 1) (hB : B ≠ 0) (hdvd : A ∣ B) :
    padicValNat p A ≤ padicValNat p B :=
  (Nat.pow_dvd_iff_le_padicValNat hp hB).mp (pow_padicValNat_dvd.trans hdvd)

lemma padicValNat_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat p (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat p (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ x ∈ s, f x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul ha0 hs0,
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma padicValNat_factorial_eq_sum {p : ℕ} [Fact p.Prime] :
    ∀ K : ℕ, padicValNat p K.factorial = ∑ r ∈ Finset.Ico 1 (K + 1), padicValNat p r
  | 0 => by simp
  | K + 1 => by
    rw [Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero K) (Nat.factorial_ne_zero K),
      padicValNat_factorial_eq_sum K,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ K + 1), add_comm]

-- Piece 3: Prime p ≡ 3 (mod 4)

lemma prime_dvd_sq_add_sq_of_mod_four_eq_three {p a b : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3)
    (hdvd : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  have hpri : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have hfac : ((a ^ 2 + b ^ 2 : ℕ) : GaussianInt) =
      (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) * ⟨(a : ℤ), -(b : ℤ)⟩ := by
    ext <;> simp [sq]
    ring
  have hdvdG : (p : GaussianInt) ∣ ((a ^ 2 + b ^ 2 : ℕ) : GaussianInt) := by
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨(c : GaussianInt), by rw [hc, Nat.cast_mul]⟩
  rw [hfac] at hdvdG
  rcases hpri.dvd_or_dvd hdvdG with h1 | h2
  · rw [← Int.cast_natCast p, Zsqrtd.intCast_dvd] at h1
    exact ⟨Int.ofNat_dvd.mp h1.1, Int.ofNat_dvd.mp h1.2⟩
  · rw [← Int.cast_natCast p, Zsqrtd.intCast_dvd, dvd_neg] at h2
    exact ⟨Int.ofNat_dvd.mp h2.1, Int.ofNat_dvd.mp h2.2⟩

lemma padicValNat_sq_add_sq_le_of_mod_four_eq_three {p r m : ℕ} [hp : Fact p.Prime]
    (hp3 : p % 4 = 3) (hr : r ≠ 0) :
    padicValNat p (r ^ 2 + m ^ 2) ≤ 2 * padicValNat p r := by
  let t : ℕ := padicValNat p r
  let u : ℕ := r.divMaxPow p
  have hru : p ^ t * u = r := Nat.pow_padicValNat_mul_divMaxPow p r
  have hnu : ¬ p ∣ u := Nat.not_dvd_divMaxPow hp.out.one_lt hr
  have hpos : r ^ 2 + m ^ 2 ≠ 0 := by positivity
  by_contra hgt
  have hle : 2 * t + 1 ≤ padicValNat p (r ^ 2 + m ^ 2) := by omega
  have hdvd_sum : p ^ (2 * t + 1) ∣ r ^ 2 + m ^ 2 :=
    (Nat.pow_dvd_iff_le_padicValNat hp.out.ne_one hpos).mpr hle
  have hr2 : r ^ 2 = p ^ (2 * t) * u ^ 2 := by rw [← hru]; ring
  have hdvd_r2 : p ^ (2 * t) ∣ r ^ 2 := ⟨u ^ 2, hr2⟩
  have hdvd_2t : p ^ (2 * t) ∣ r ^ 2 + m ^ 2 :=
    (Nat.pow_dvd_pow p (by omega : 2 * t ≤ 2 * t + 1)).trans hdvd_sum
  have hdvd_m2 : p ^ (2 * t) ∣ m ^ 2 := (Nat.dvd_add_right hdvd_r2).mp hdvd_2t
  have hdvd_m : p ^ t ∣ m := by
    by_cases hm0 : m = 0
    · subst hm0; exact dvd_zero _
    · have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
      have hvm := (Nat.pow_dvd_iff_le_padicValNat hp.out.ne_one hm2_ne).mp hdvd_m2
      rw [padicValNat.pow] at hvm
      exact (Nat.pow_dvd_iff_le_padicValNat hp.out.ne_one hm0).mpr (by omega)
  obtain ⟨v, rfl⟩ := hdvd_m
  have hsum_eq : r ^ 2 + (p ^ t * v) ^ 2 = p ^ (2 * t) * (u ^ 2 + v ^ 2) := by
    rw [hr2]; ring
  rw [hsum_eq, pow_succ] at hdvd_sum
  have hp_pos : 0 < p ^ (2 * t) := pow_pos hp.out.pos (2 * t)
  have hdvd_uv : p ∣ u ^ 2 + v ^ 2 := (Nat.mul_dvd_mul_iff_left hp_pos).mp hdvd_sum
  exact hnu (prime_dvd_sq_add_sq_of_mod_four_eq_three hp3 hdvd_uv).1

lemma pow_log_dvd_of_mod_four_eq_three {n m p : ℕ} (hn : 0 < n) (hper : IsPeriod n m)
    (hp_prime : p.Prime) (hp3 : p % 4 = 3) :
    p ^ Nat.log p n ∣ m := by
  have : Fact p.Prime := ⟨hp_prime⟩
  let e : ℕ := Nat.log p n
  rcases eq_or_ne e 0 with he0 | he_ne
  · change p ^ e ∣ m
    rw [he0, pow_zero]
    exact one_dvd m
  · have he1 : 1 ≤ e := by omega
    have hm0 : m ≠ 0 := hper.1.ne'
    let K : ℕ := p ^ e
    have hK_le : K ≤ n := Nat.pow_log_le_self p hn.ne'
    have hK_gt1 : 1 < K := by
      calc
        1 < p ^ 1 := by rw [pow_one]; exact hp_prime.one_lt
        _ ≤ p ^ e := Nat.pow_le_pow_right hp_prime.pos he1
    have hdvd_prod := norm_prod_dvd hper hK_gt1.le hK_le
    have hprod_ne : (∏ r ∈ Finset.range K, (r ^ 2 + m ^ 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => by positivity
    have hv_le := padicValNat_le_of_dvd hp_prime.ne_one hprod_ne hdvd_prod
    have hv_lhs : 2 * e + 2 * (∑ r ∈ Finset.Ico 1 K, padicValNat p r) ≤
        padicValNat p (2 * K.factorial ^ 2) := by
      have hf0 : K.factorial ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.factorial_ne_zero K)
      rw [padicValNat.mul (by norm_num) hf0, padicValNat.pow,
        padicValNat_factorial_eq_sum K, Finset.sum_Ico_succ_top hK_gt1.le]
      have hvK : padicValNat p K = e := padicValNat.prime_pow e
      rw [hvK]
      omega
    have hrange_split : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hv_rhs_eq : padicValNat p (∏ r ∈ Finset.range K, (r ^ 2 + m ^ 2)) =
        2 * padicValNat p m +
          ∑ r ∈ Finset.Ico 1 K, padicValNat p (r ^ 2 + m ^ 2) := by
      rw [ padicValNat_prod _ _ (fun _ _ => by positivity), hrange_split,
        Finset.sum_insert (by simp)]
      simp [padicValNat.pow]
    have hsum_bd : (∑ r ∈ Finset.Ico 1 K, padicValNat p (r ^ 2 + m ^ 2)) ≤
        2 * ∑ r ∈ Finset.Ico 1 K, padicValNat p r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      exact padicValNat_sq_add_sq_le_of_mod_four_eq_three hp3 (by omega)
    by_contra hndvd
    have hvm_lt : padicValNat p m < e := by
      by_contra hge
      exact hndvd ((Nat.pow_dvd_iff_le_padicValNat hp_prime.ne_one hm0).mpr (by omega))
    omega

-- Piece 4: Prime p = 2 by Induction on the Exponent

lemma pow_two_dvd_step {n m : ℕ} (hn : 0 < n) (hper : IsPeriod n m) :
    ∀ d : ℕ, d ≤ Nat.log 2 n → 2 ^ d ∣ m
  | 0, _ => by simp
  | k + 1, hk => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ih : 2 ^ k ∣ m := pow_two_dvd_step hn hper k (by omega)
    have hm0 : m ≠ 0 := hper.1.ne'
    let K : ℕ := 2 ^ (k + 1)
    have hK_le : K ≤ n :=
      (Nat.pow_le_pow_right (by omega) hk).trans (Nat.pow_log_le_self 2 hn.ne')
    have hK_gt1 : 1 < K := by
      dsimp only [K]
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdvd_prod := norm_prod_dvd hper hK_gt1.le hK_le
    have hprod_ne : (∏ r ∈ Finset.range K, (r ^ 2 + m ^ 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => by positivity
    have hv_le := padicValNat_le_of_dvd (p := 2) (by decide) hprod_ne hdvd_prod
    have hv_lhs : padicValNat 2 (2 * K.factorial ^ 2) =
        2 * k + 3 + 2 * ∑ r ∈ Finset.Ico 1 K, padicValNat 2 r := by
      have hf0 : K.factorial ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.factorial_ne_zero K)
      rw [padicValNat.mul (by norm_num) hf0, padicValNat_self, padicValNat.pow,
        padicValNat_factorial_eq_sum K, Finset.sum_Ico_succ_top hK_gt1.le]
      have hvK : padicValNat 2 K = k + 1 := padicValNat.prime_pow (k + 1)
      rw [hvK]
      omega
    by_contra hndvd
    have hvm_le : padicValNat 2 m ≤ k := by
      by_contra hgt
      exact hndvd ((Nat.pow_dvd_iff_le_padicValNat (by omega) hm0).mpr (by omega))
    -- Term r = 2 ^ k
    have hv_mid : padicValNat 2 ((2 ^ k) ^ 2 + m ^ 2) ≤ 2 * padicValNat 2 (2 ^ k) + 1 := by
      rw [padicValNat.prime_pow k]
      obtain ⟨w, hw⟩ := ih
      have hw_odd : ¬ 2 ∣ w := by
        rintro ⟨q, rfl⟩
        apply hndvd
        refine ⟨q, ?_⟩
        rw [hw, pow_succ]
        ring
      have hnot4 : ¬ 4 ∣ 1 + w ^ 2 := by
        have hmod2 : w % 2 = 1 := by omega
        have hdecomp : w = 2 * (w / 2) + 1 := by omega
        have hsq : 1 + w ^ 2 = 4 * ((w / 2) ^ 2 + w / 2) + 2 := by
          conv_lhs => rw [hdecomp]
          ring
        omega
      by_contra hgt
      have hge : 2 * k + 2 ≤ padicValNat 2 ((2 ^ k) ^ 2 + m ^ 2) := by omega
      have hsum_ne : (2 ^ k) ^ 2 + m ^ 2 ≠ 0 := by positivity
      have hdvd2 : 2 ^ (2 * k + 2) ∣ (2 ^ k) ^ 2 + m ^ 2 :=
        (Nat.pow_dvd_iff_le_padicValNat (by omega) hsum_ne).mpr hge
      have hsum_eq : (2 ^ k) ^ 2 + m ^ 2 = 2 ^ (2 * k) * (1 + w ^ 2) := by
        rw [hw]; ring
      have hpow_eq : 2 ^ (2 * k + 2) = 2 ^ (2 * k) * 4 := by ring
      rw [hsum_eq, hpow_eq] at hdvd2
      exact hnot4 ((Nat.mul_dvd_mul_iff_left (by positivity)).mp hdvd2)
    -- Terms r ∈ Ico 1 K with r ≠ 2 ^ k
    have hv_other : ∀ r ∈ Finset.Ico 1 K, r ≠ 2 ^ k →
        padicValNat 2 (r ^ 2 + m ^ 2) ≤ 2 * padicValNat 2 r := by
      intro r hr hne
      obtain ⟨hr1, hrK⟩ := Finset.mem_Ico.mp hr
      have hndvd_rk : ¬ 2 ^ k ∣ r := by
        rintro ⟨q, rfl⟩
        have h2k_pos : 0 < 2 ^ k := by positivity
        have hq1 : 1 ≤ q := by
          by_contra hq0
          have : q = 0 := by omega
          subst this; simp at hr1
        have hq2 : q < 2 := by
          dsimp only [K] at hrK
          rw [pow_succ] at hrK
          exact (Nat.mul_lt_mul_left h2k_pos).mp hrK
        have hq_eq : q = 1 := by omega
        subst hq_eq
        exact hne (mul_one _)
      let t : ℕ := padicValNat 2 r
      let u : ℕ := r.divMaxPow 2
      have hru : 2 ^ t * u = r := Nat.pow_padicValNat_mul_divMaxPow 2 r
      have hnu : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by omega) (by omega)
      have ht_lt : t < k := by
        by_contra hge
        exact hndvd_rk ((Nat.pow_dvd_pow 2 (by omega : k ≤ t)).trans pow_padicValNat_dvd)
      by_contra hgt
      have hge : 2 * t + 1 ≤ padicValNat 2 (r ^ 2 + m ^ 2) := by omega
      have hsum_ne : r ^ 2 + m ^ 2 ≠ 0 := by positivity
      have hdvd_sum : 2 ^ (2 * t + 1) ∣ r ^ 2 + m ^ 2 :=
        (Nat.pow_dvd_iff_le_padicValNat (by omega) hsum_ne).mpr hge
      have hdvd_m_t1 : 2 ^ (t + 1) ∣ m :=
        (Nat.pow_dvd_pow 2 (by omega : t + 1 ≤ k)).trans ih
      have hdvd_m2 : 2 ^ (2 * t + 1) ∣ m ^ 2 := by
        obtain ⟨z, rfl⟩ := hdvd_m_t1
        refine ⟨2 * z ^ 2, ?_⟩
        ring
      have hdvd_r2 : 2 ^ (2 * t + 1) ∣ r ^ 2 := (Nat.dvd_add_left hdvd_m2).mp hdvd_sum
      have hr2_eq : r ^ 2 = 2 ^ (2 * t) * u ^ 2 := by rw [← hru]; ring
      rw [hr2_eq, pow_succ] at hdvd_r2
      have hdvd_u2 : 2 ∣ u ^ 2 := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hdvd_r2
      exact hnu (Nat.prime_two.dvd_of_dvd_pow hdvd_u2)
    have hrange_split : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hv_rhs_eq : padicValNat 2 (∏ r ∈ Finset.range K, (r ^ 2 + m ^ 2)) =
        2 * padicValNat 2 m +
          ∑ r ∈ Finset.Ico 1 K, padicValNat 2 (r ^ 2 + m ^ 2) := by
      rw [padicValNat_prod _ _ (fun _ _ => by positivity), hrange_split,
        Finset.sum_insert (by simp)]
      simp [padicValNat.pow]
    have hmid_mem : 2 ^ k ∈ Finset.Ico 1 K := by
      rw [Finset.mem_Ico]
      refine ⟨Nat.one_le_pow k 2 (by omega), ?_⟩
      dsimp only [K]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hsum_bd : (∑ r ∈ Finset.Ico 1 K, padicValNat 2 (r ^ 2 + m ^ 2)) ≤
        2 * (∑ r ∈ Finset.Ico 1 K, padicValNat 2 r) + 1 := by
      have h1 := Finset.add_sum_erase (Finset.Ico 1 K)
        (fun r => padicValNat 2 (r ^ 2 + m ^ 2)) hmid_mem
      have h2 := Finset.add_sum_erase (Finset.Ico 1 K) (padicValNat 2) hmid_mem
      have herase_bd : (∑ r ∈ (Finset.Ico 1 K).erase (2 ^ k), padicValNat 2 (r ^ 2 + m ^ 2)) ≤
          2 * ∑ r ∈ (Finset.Ico 1 K).erase (2 ^ k), padicValNat 2 r := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
        exact hv_other r hmem hne
      omega
    omega

-- Piece 5: Pairwise Coprime Product Divisibility and H2

theorem prove_H2 : OMA.R_oeis_a392059_R1.H2 := by
  dsimp only [OMA.R_oeis_a392059_R1.H2]
  intro n hn m hm
  let S : Finset ℕ := n.primesLE.filter (fun p => p = 2 ∨ p % 4 = 3)
  have hcop : (S : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun p : ℕ => ((p ^ Nat.log p n : ℕ) : ℤ)) := by
    intro p hp q hq hpq
    have hp_pr : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
    have hcop_pq : Nat.Coprime p q :=
      hp_pr.coprime_iff_not_dvd.mpr fun hdvd =>
        hpq ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdvd)
    exact (hcop_pq.pow (Nat.log p n) (Nat.log q n)).isCoprime
  have hdvd_each : ∀ p ∈ S, ((p ^ Nat.log p n : ℕ) : ℤ) ∣ (m : ℤ) := by
    intro p hp
    apply Int.ofNat_dvd.mpr
    obtain ⟨hp_le, hp_cond⟩ := Finset.mem_filter.mp hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp_le
    rcases hp_cond with rfl | hp3
    · exact pow_two_dvd_step hn hm (Nat.log 2 n) le_rfl
    · exact pow_log_dvd_of_mod_four_eq_three hn hm hp_pr hp3
  have ha_dvdZ : ((a n : ℕ) : ℤ) ∣ (m : ℤ) := by
    unfold a
    rw [Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime hcop hdvd_each
  exact Nat.le_of_dvd hm.1 (Int.ofNat_dvd.mp ha_dvdZ)


end OeisA392059H2

theorem OMA.solution : OMA.R_oeis_a392059_R1.H2 :=
  OeisA392059H2.prove_H2
