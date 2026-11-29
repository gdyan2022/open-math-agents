import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1
import Mathlib

/-! Exact ordinary suppliers of five under the sparse-set hypothesis.
At binary exponent at least twelve, exactly one of 19 and 79 occurs in n.
That prime has exponent one and supplies five. The simultaneous presence of
13 and 103, and the presence of 139, are excluded at the indicated thresholds.
The estimates use the sparse balance and small-prime cases of @adammcarter. -/

/-
The ordinary support of an admissible sparse exceptional set contains five. Its
shift accounts for the entire supply to three. The argument uses the sparse
Graham bound of @adammcarter, including that author's balance normalization.
The refined weights below follow the first small ordinary predecessors of
7, 11, 13, 31, 43, 61 and 127.
-/
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace FermatFiveSupplier

private def weight (p : ℕ) : ℚ :=
  if p = 3 then (4/3)*(12/11)*(44/43)*(1376/1374) else
  if p = 7 then (8/7)*(14/13)*(104/102) else
  if p = 11 then (12/11)*(44/43)*(1376/1374) else
  if p = 13 then (14/13)*(104/102) else
  if p = 31 then (32/31)*(62/61)*(488/486) else
  if p = 43 then (44/43)*(1376/1374) else
  if p = 61 then (62/61)*(488/486) else
  if p = 127 then (128/127)*(762/760) else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight]
  by_cases h11 : p = 11
  · subst p; norm_num [weight]
  by_cases h13 : p = 13
  · subst p; norm_num [weight]
  by_cases h31 : p = 31
  · subst p; norm_num [weight]
  by_cases h43 : p = 43
  · subst p; norm_num [weight]
  by_cases h61 : p = 61
  · subst p; norm_num [weight]
  by_cases h127 : p = 127
  · subst p; norm_num [weight]
  simpa [weight, h3, h7, h11, h13, h31, h43, h61, h127] using one_add_le_B hp.two_le

/-- Below the first unrestricted predecessor, only five binary multipliers
need to be tested. Other multipliers have two odd factors at least c. -/
private theorem small_predecessors {c p t : ℕ} (accept : ℕ → Prop) (hp : p.Prime)
    (big : ∀ x, t ≤ x → accept x)
    (table : ∀ j : Fin 5, (c * 2 ^ (j : ℕ) - 1).Prime → accept (c * 2 ^ (j : ℕ) - 1))
    (hbin : t + 1 ≤ c * 32) (hodd : t + 1 ≤ 2 * c * c)
    (sh : (∃ i, p + 1 = c * 2 ^ i) ∨ 2 * c * c ≤ p + 1) : accept p := by
  rcases sh with ⟨i, hi⟩ | h
  · by_cases hi5 : i < 5
    · have he : c * 2 ^ i - 1 = p := by omega
      have hprime : (c * 2 ^ i - 1).Prime := by simpa only [he] using hp
      have hacc : accept (c * 2 ^ i - 1) := table ⟨i, hi5⟩ hprime
      rwa [he] at hacc
    · have hp2 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : c * 32 ≤ c * 2 ^ i := Nat.mul_le_mul_left c hp2
      exact big p (by omega)
  · exact big p (by omega)

theorem five_in_balance {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ (K' : ℚ) / K *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) : 5 ∈ P := by
  by_contra h5
  apply master hP hN hK hKK E hm weight (fun p hp => weight_bounds (hP p hp).1)
  · intro p hp c hc hd hmin hchanged
    have hp' := (hP p hp).1
    have hp2 := (hP p hp).2
    have hup := (weight_bounds hp').2
    have parentShape (hc127 : c ≤ 127) :
        (∃ i, p + 1 = c * 2 ^ i) ∨ 2 * c * c ≤ p + 1 := by
      have h2 : 2 ∣ p + 1 := by
        rcases hp'.eq_two_or_odd with he | ho
        · exact False.elim ((hP p hp).2 he)
        · omega
      apply child_cases (by omega) h2 (hP c hc).1 (hP c hc).2 hd
      intro r hr hr2 hrd
      by_cases hrN : r ∈ N
      · have := (hN r hrN).2.1
        omega
      · exact hmin r hr hr2 hrN hrd
    by_cases h3 : c = 3
    · subst c
      have h9 := (facts hP hK E).2.2.2.2.2.1 3 (by decide) (by decide)
        (small_notMem hN (by decide)) p hp
      have hne5 : p ≠ 5 := by rintro rfl; exact h5 hp
      have hchoices : p = 11 ∨ 23 ≤ p := by
        by_contra! hn
        have hsmall : p < 23 := by omega
        interval_cases p <;> first | omega | (norm_num at hp'; done)
      rcases hchoices with rfl | hlarge
      · norm_num [weight]
      · exact step_ge (by decide : 2 ≤ 23) hlarge hup (by norm_num [weight])
    by_cases h7 : c = 7
    · subst c
      have hchoices := small_predecessors (c := 7) (t := 27) (fun x => x = 13 ∨ 27 ≤ x)
        hp' (fun _ h => Or.inr h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      rcases hchoices with rfl | hlarge
      · norm_num [weight]
      · exact step_ge (by decide : 2 ≤ 27) hlarge hup (by norm_num [weight])
    by_cases h11 : c = 11
    · subst c
      have hchoices := small_predecessors (c := 11) (t := 109) (fun x => x = 43 ∨ 109 ≤ x)
        hp' (fun _ h => Or.inr h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      rcases hchoices with rfl | hlarge
      · norm_num [weight]
      · exact step_ge (by decide : 2 ≤ 109) hlarge hup (by norm_num [weight])
    by_cases h13 : c = 13
    · subst c
      have hchoices := small_predecessors (c := 13) (t := 103) (fun x => 103 ≤ x)
        hp' (fun _ h => h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      exact step_ge (by decide : 2 ≤ 103) hchoices hup (by norm_num [weight])
    by_cases h31 : c = 31
    · subst c
      have hchoices := small_predecessors (c := 31) (t := 123) (fun x => x = 61 ∨ 123 ≤ x)
        hp' (fun _ h => Or.inr h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      rcases hchoices with rfl | hlarge
      · norm_num [weight]
      · exact step_ge (by decide : 2 ≤ 123) hlarge hup (by norm_num [weight])
    by_cases h43 : c = 43
    · subst c
      have hchoices := small_predecessors (c := 43) (t := 1375) (fun x => 1375 ≤ x)
        hp' (fun _ h => h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      exact step_ge (by decide : 2 ≤ 1375) hchoices hup (by norm_num [weight])
    by_cases h61 : c = 61
    · subst c
      have hchoices := small_predecessors (c := 61) (t := 487) (fun x => 487 ≤ x)
        hp' (fun _ h => h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      exact step_ge (by decide : 2 ≤ 487) hchoices hup (by norm_num [weight])
    by_cases h127 : c = 127
    · subst c
      have hchoices := small_predecessors (c := 127) (t := 761) (fun x => 761 ≤ x)
        hp' (fun _ h => h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      exact step_ge (by decide : 2 ≤ 761) hchoices hup (by norm_num [weight])
    exact False.elim (hchanged (by simp [weight, h3, h7, h11, h13, h31, h43, h61, h127]))
  · norm_num [weight]
  · norm_num [weight]

end FermatFiveSupplier

/-
Adapted from @adammcarter's three sparse-kernel path estimates
`case3_ii`, `case3_iii` and `case3_iv`. In those estimates a five supplied
by the binary seed had no ordinary supplier. Here a five with an ordinary
supplier above a prescribed cutoff receives a factor (t+1)/(t-1) instead.
The bounds hold whenever five belongs to the ordinary support.
-/
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace FermatFiveBound
theorem case_ii {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h5 : 5 ∈ P) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → 415 ≤ p) (h13 : 13 ∉ P) : False := by
  have h3 := (facts hP hK E).1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    (facts hP hK E).2.2.1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 * (416 / 414) else if p = 5 then 6 / 5 * (416 / 414) else
      if p = 7 then 8 / 7 * (224 / 222) else if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 * (416 / 414) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (416 / 414) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e127 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      rw [b5]
      exact step_ge (t := 415) (by norm_num) (T5 p hp hd) (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ p := R7 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem case_iii {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h5 : 5 ∈ P) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → 661 ≤ p) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∉ P) : False := by
  have h3 := (facts hP hK E).1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    (facts hP hK E).2.2.1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  have h11 : 11 ∉ P := fun h => by
    have := T3 11 h (by norm_num)
    omega
  have h17 : 17 ∉ P := fun h => by
    have := T3 17 h (by norm_num)
    omega
  have h43 : 43 ∉ P := fun h => h11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 43 h (by norm_num))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 * (662 / 660) else if p = 5 then 6 / 5 * (662 / 660) else
      if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else
      if p = 13 then 14 / 13 * (1664 / 1662) else if p = 31 then 1 else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 * (662 / 660) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (662 / 660) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e13 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      rw [b5]
      exact step_ge (t := 661) (by norm_num) (T5 p hp hd) (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 1663 ≤ p := R13 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h17 (S1 17 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (fun h => h43 (S1 43 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h103 (h ▸ hp))
      rw [b13]
      exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem case_iv {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h5 : 5 ∈ P) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → 47637 ≤ p) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∈ P) : False := by
  have h3 := (facts hP hK E).1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    (facts hP hK E).2.2.1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  have h127 : 127 ∉ P := by
    intro h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h103
      · exact h127
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 * (47638 / 47636) else if p = 5 then 6 / 5 * (47638 / 47636) else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 822)) else
      if p = 103 then 104 / 103 * (824 / 822) else if p = 31 then 1 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 * (47638 / 47636) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (47638 / 47636) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 822)) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 822) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      rw [b5]
      exact step_ge (t := 47637) (by norm_num) (T5 p hp hd) (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      have hge : 823 ≤ p := R103 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b103]
      exact step_ge (t := 823) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e7 e13 e103 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

/-- The congruence and the bound are simultaneous. Here P consists of ordinary primes. -/
theorem five_has_small_supplier {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h5 : 5 ∈ P) :
    ∃ w ∈ P, 5 ∣ w + 1 ∧ w < 47637 ∧ w % 3 = 1 ∧ ¬ 25 ∣ w + 1 := by
  have hex : ∃ w ∈ P, 5 ∣ w + 1 ∧ w < 47637 := by
    by_contra! hno
    by_cases h13 : 13 ∈ P
    · have h7 := (facts hP hK E).1 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 13 h13 (by norm_num)
      by_cases h103 : 103 ∈ P
      · exact case_iv hP hN hK hKK E hm h5 hno h7 h13 h103
      · exact case_iii hP hN hK hKK E hm h5 (fun w hw hd => by have := hno w hw hd; omega) h7 h13 h103
    · exact case_ii hP hN hK hKK E hm h5 (fun w hw hd => by have := hno w hw hd; omega) h13
  obtain ⟨w, hw, hd, hlt⟩ := hex
  have hne5 : w ≠ 5 := by rintro rfl; norm_num at hd
  have hne3 : w ≠ 3 := by rintro rfl; norm_num at hd
  have hnot : ¬ 3 ∣ w := fun h3 =>
    hne3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hP w hw).1).mp h3).symm
  have hnext : ¬ 3 ∣ w + 1 := fun h3 => hne5
    ((facts hP hK E).2.2.1 3 (by decide) (by decide) (small_notMem hN (by decide)) w hw 5 h5 h3 (by decide))
  have hsq := (facts hP hK E).2.2.2.2.2.1 5 (by decide) (by decide) (small_notMem hN (by decide)) w hw
  exact ⟨w, hw, hd, hlt, by omega, hsq⟩

end FermatFiveBound

/- The sparse Graham inequality of @adammcarter is used with its binary
factor at exponent twelve. One additional predecessor past 103 gives a
supplier of five below 1200 when thirteen and 103 both occur. -/
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace FermatFiveSharp

theorem master_twelve {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 12 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 4097 / 4096 * (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * (2101 / 2097) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound (fun z hz => ⟨(hN z hz).1, (hN z hz).2.2⟩) _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h | h
    · exact absurd h hqP.2
    · omega
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3 : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hN z hz).2.2
      exact div_nonneg (by linarith) (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  -- the equation over ℚ
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 4097 / 4096 := by
    have h2 : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 12 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 4097 / 4096 * ((K' : ℚ) / K) :=
    mul_le_mul_of_nonneg_right hT hKr0
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
  have hD : (K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) ≤
      2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) :=
    mul_le_mul_of_nonneg_right hKK.2 hM0
  have hfinal : (2 : ℚ) ≤
      4097 / 4096 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 4097 / 4096 * ((K' : ℚ) / K) *
          ((∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
            ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := hC
      _ = 4097 / 4096 * ((K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ 4097 / 4096 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  linarith

private theorem floor103 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 103 ≤ r) :
    p = 823 ∨ 1647 ≤ p := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  have he : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact False.elim (hp2 h)
    · omega
  rcases child_cases (by omega) he (by decide : Nat.Prime 103) (by decide) hd hmin with ⟨i, hi⟩ | h
  · by_cases hi4 : 4 ≤ i
    · have hpow : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi4
      right
      omega
    · have hbound : i < 4 := by omega
      interval_cases i <;> norm_num at hi <;> first | (right; omega) | (left; omega) |
        (obtain rfl : p = _ := Nat.succ_injective hi; norm_num at hp)
  · omega

private theorem floor823 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 823 ∣ p + 1)
    (hnot3 : ¬ 3 ∣ p + 1) : 6583 ≤ p := by
  have he : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact False.elim (hp2 h)
    · omega
  obtain ⟨k,hk⟩ := hd
  have h1 : p ≠ 1645 := by rintro rfl; norm_num at hp
  have h2 : p ≠ 3291 := by rintro rfl; norm_num at hp
  omega

theorem sharp_case {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 12 ≤ m) (h5 : 5 ∈ P) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → 1200 ≤ p) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∈ P) : False := by
  have h3 := (facts hP hK E).1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    (facts hP hK E).2.2.1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  have h127 : 127 ∉ P := by
    intro h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h103
      · exact h127
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 * (1201 / 1199) else if p = 5 then 6 / 5 * (1201 / 1199) else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * ((824 / 823) * (6584 / 6582)))) else
      if p = 13 then 14 / 13 * (104 / 103 * ((824 / 823) * (6584 / 6582))) else
      if p = 103 then 104 / 103 * ((824 / 823) * (6584 / 6582)) else if p = 823 then (824 / 823) * (6584 / 6582) else if p = 31 then 1 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 * (1201 / 1199) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (1201 / 1199) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * ((824 / 823) * (6584 / 6582)))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * ((824 / 823) * (6584 / 6582))) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * ((824 / 823) * (6584 / 6582)) := by rw [hβ]; norm_num
  have b823 : β 823 = (824 / 823) * (6584 / 6582) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e823 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e823 : p = 823
    · subst e823; rw [b823]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e7 e13 e103 e823 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_twelve hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      rw [b5]
      exact step_ge (t := 1200) (by norm_num) (T5 p hp hd) (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      have hfloor := floor103 (hP p hp).1 hd
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := (hN r hrN).2.1; omega
          else hmin r hr hr2 hrN hrd)
      rcases hfloor with rfl | hge
      · rw [b103, b823]; norm_num
      · rw [b103]
        exact step_ge (t := 1647) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e823 : c = 823
    · subst e823
      have hnot3 : ¬ 3 ∣ p + 1 := fun hh => by
        have := hmin 3 (by decide) (by decide) (small_notMem hN (by decide)) hh
        omega
      rw [b823]
      exact step_ge (t := 6583) (by decide) (floor823 (hP p hp).1 (hP p hp).2 hd hnot3)
        (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num


private theorem no_supplier_window {w : ℕ} (hw : w.Prime) (hlo : 171 ≤ w)
    (hhi : w < 1200) (h3 : w % 3 = 1) (h5 : 5 ∣ w + 1) (h25 : ¬25 ∣ w + 1)
    (hsmall : ∀ r : ℕ, r.Prime → r < 128 → r ∣ w + 1 → r = 2 ∨ r = 5 ∨ r = 103) : False := by
  have hodd : w % 2 = 1 := hw.eq_two_or_odd.resolve_left (by omega)
  let k := w / 30
  let r := w % 30
  have hr : r < 30 := Nat.mod_lt _ (by decide)
  have he : w = 30 * k + r := by dsimp [k, r]; omega
  have hk : w = 30 * k + 19 := by interval_cases r <;> omega
  have kl : 6 ≤ k := by omega
  have kh : k ≤ 39 := by omega
  interval_cases k
  · omega
  · have he := hsmall 23 (by decide) (by decide) (by omega)
    omega
  · obtain rfl : w = 259 := by omega
    norm_num at hw
  · obtain rfl : w = 289 := by omega
    norm_num at hw
  · obtain rfl : w = 319 := by omega
    norm_num at hw
  · omega
  · have he := hsmall 19 (by decide) (by decide) (by omega)
    omega
  · have he := hsmall 41 (by decide) (by decide) (by omega)
    omega
  · have he := hsmall 11 (by decide) (by decide) (by omega)
    omega
  · obtain rfl : w = 469 := by omega
    norm_num at hw
  · omega
  · obtain rfl : w = 529 := by omega
    norm_num at hw
  · obtain rfl : w = 559 := by omega
    norm_num at hw
  · obtain rfl : w = 589 := by omega
    norm_num at hw
  · have he := hsmall 31 (by decide) (by decide) (by omega)
    omega
  · obtain rfl : w = 649 := by omega
    norm_num at hw
  · obtain rfl : w = 679 := by omega
    norm_num at hw
  · have he := hsmall 71 (by decide) (by decide) (by omega)
    omega
  · have he := hsmall 37 (by decide) (by decide) (by omega)
    omega
  · have he := hsmall 7 (by decide) (by decide) (by omega)
    omega
  · obtain rfl : w = 799 := by omega
    norm_num at hw
  · have he := hsmall 83 (by decide) (by decide) (by omega)
    omega
  · have he := hsmall 43 (by decide) (by decide) (by omega)
    omega
  · obtain rfl : w = 889 := by omega
    norm_num at hw
  · have he := hsmall 23 (by decide) (by decide) (by omega)
    omega
  · obtain rfl : w = 949 := by omega
    norm_num at hw
  · obtain rfl : w = 979 := by omega
    norm_num at hw
  · have he := hsmall 101 (by decide) (by decide) (by omega)
    omega
  · have he := hsmall 13 (by decide) (by decide) (by omega)
    omega
  · have he := hsmall 107 (by decide) (by decide) (by omega)
    omega
  · obtain rfl : w = 1099 := by omega
    norm_num at hw
  · have he := hsmall 113 (by decide) (by decide) (by omega)
    omega
  · obtain rfl : w = 1159 := by omega
    norm_num at hw
  · obtain rfl : w = 1189 := by omega
    norm_num at hw

/-- The branch containing both 13 and 103 is impossible from binary exponent twelve. -/
theorem exclude_thirteen_and_103 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 12 ≤ m) (h5 : 5 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) : False := by
  obtain ⟨mem, _, unique, _, _, square, _, _⟩ := facts hP hK E
  have small {x : ℕ} (hx : x < 128) : x ∉ N := small_notMem hN hx
  have h3 := mem 3 (by decide) (by decide) (small (by decide)) 5 h5 (by decide)
  have h7 := mem 7 (by decide) (by decide) (small (by decide)) 13 h13 (by decide)
  have hex : ∃ w ∈ P, 5 ∣ w + 1 ∧ w < 1200 := by
    by_contra! hno
    exact sharp_case hP hN hK hKK E hm h5 hno h7 h13 h103
  obtain ⟨w, hw, hd, hhi⟩ := hex
  let T : Finset ℕ := {3,5,7,13,103}
  have hT : T ⊆ P := by
    intro r hr
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
  have floor (x : ℕ) (hx : x ∈ P) (ho : x ∉ T) : 171 ≤ x := by
    have hprod := S_abund hP (K_pos hN hK) hKK.1 E (Finset.insert_subset hx hT)
    rw [Finset.prod_insert ho, Finset.prod_insert ho] at hprod
    have huu : (∏ y ∈ T, (y + 1)) = 279552 := by dsimp [T]; decide
    have hdd : (∏ y ∈ T, y) = 140595 := by dsimp [T]; decide
    rw [huu, hdd] at hprod
    omega
  have hwT : w ∉ T := by
    intro hr
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
  have hlo := floor w hw hwT
  have nodiv3 : ¬3 ∣ w := fun hh => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hP w hw).1).mp hh
    omega
  have nodiv3plus : ¬3 ∣ w + 1 := fun hh => by
    have := unique 3 (by decide) (by decide) (small (by decide)) w hw 5 h5 hh (by decide)
    omega
  apply no_supplier_window (hP w hw).1 hlo hhi (by omega) hd
    (square 5 (by decide) (by decide) (small (by decide)) w hw)
  intro r hr hr128 hrdiv
  by_cases hr2 : r = 2
  · exact Or.inl hr2
  have hrP := mem r hr hr2 (small hr128) w hw hrdiv
  by_cases hrT : r ∈ T
  · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hrT
    rcases hrT with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (nodiv3plus hrdiv)
    · exact Or.inr (Or.inl rfl)
    · have := unique 7 (by decide) (by decide) (small (by decide)) w hw 13 h13 hrdiv (by decide)
      omega
    · have := unique 13 (by decide) (by decide) (small (by decide)) w hw 103 h103 hrdiv (by decide)
      omega
    · exact Or.inr (Or.inr rfl)
  · have := floor r hrP hrT
    omega

end FermatFiveSharp

/- A simple 139 would supply both five and seven. Seven then cannot have a
predecessor under the least-ordinary-divisor choice in @adammcarter's master bound. -/
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace FermatNo139

private def weight (p : ℕ) : ℚ :=
  if p = 3 then (8/5)*(140/138) else
  if p = 5 then (6/5)*(140/138) else
  if p = 7 then 8/7 else
  if p = 31 then (32/31)*(62/61)*(488/486) else
  if p = 61 then (62/61)*(488/486) else
  if p = 127 then (128/127)*(32258/32256) else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight]
  by_cases h31 : p = 31
  · subst p; norm_num [weight]
  by_cases h61 : p = 61
  · subst p; norm_num [weight]
  by_cases h127 : p = 127
  · subst p; norm_num [weight]
  simpa [weight, h3, h5, h7, h31, h61, h127] using one_add_le_B hp.two_le

private theorem small_predecessors {c p t : ℕ} (accept : ℕ → Prop) (hp : p.Prime)
    (big : ∀ x, t ≤ x → accept x)
    (table : ∀ j : Fin 5, (c * 2 ^ (j : ℕ) - 1).Prime → accept (c * 2 ^ (j : ℕ) - 1))
    (hbin : t + 1 ≤ c * 32) (hodd : t + 1 ≤ 2 * c * c)
    (sh : (∃ i, p + 1 = c * 2 ^ i) ∨ 2 * c * c ≤ p + 1) : accept p := by
  rcases sh with ⟨i, hi⟩ | h
  · by_cases hi5 : i < 5
    · have he : c * 2 ^ i - 1 = p := by omega
      have hprime : (c * 2 ^ i - 1).Prime := by simpa only [he] using hp
      have hacc : accept (c * 2 ^ i - 1) := table ⟨i, hi5⟩ hprime
      rwa [he] at hacc
    · have hp2 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : c * 32 ≤ c * 2 ^ i := Nat.mul_le_mul_left c hp2
      exact big p (by omega)
  · exact big p (by omega)

theorem exclude_139 {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ (K' : ℚ) / K *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h139 : 139 ∈ P) : False := by
  obtain ⟨mem, _, unique, _, _, _, _, _⟩ := facts hP hK E
  have h5 := mem 5 (by decide) (by decide) (small_notMem hN (by decide)) 139 h139 (by decide)
  apply master hP hN hK hKK E hm weight (fun p hp => weight_bounds (hP p hp).1)
  · intro p hp c hc hd hmin hchanged
    have hp' := (hP p hp).1
    have hup := (weight_bounds hp').2
    have parentShape (hc127 : c ≤ 127) :
        (∃ i, p + 1 = c * 2 ^ i) ∨ 2 * c * c ≤ p + 1 := by
      have h2 : 2 ∣ p + 1 := by
        rcases hp'.eq_two_or_odd with he | ho
        · exact False.elim ((hP p hp).2 he)
        · omega
      apply child_cases (by omega) h2 (hP c hc).1 (hP c hc).2 hd
      intro r hr hr2 hrd
      by_cases hrN : r ∈ N
      · have := (hN r hrN).2.1
        omega
      · exact hmin r hr hr2 hrN hrd
    by_cases h3 : c = 3
    · subst c
      obtain rfl := unique 3 (by decide) (by decide) (small_notMem hN (by decide)) p hp 5 h5 hd (by decide)
      norm_num [weight]
    by_cases h5c : c = 5
    · subst c
      obtain rfl := unique 5 (by decide) (by decide) (small_notMem hN (by decide)) p hp 139 h139 hd (by decide)
      norm_num [weight]
    by_cases h7 : c = 7
    · subst c
      obtain rfl := unique 7 (by decide) (by decide) (small_notMem hN (by decide)) p hp 139 h139 hd (by decide)
      have := hmin 5 (by decide) (by decide) (small_notMem hN (by decide)) (by decide)
      omega
    by_cases h31 : c = 31
    · subst c
      have hchoices := small_predecessors (c := 31) (t := 123) (fun x => x = 61 ∨ 123 ≤ x)
        hp' (fun _ h => Or.inr h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      rcases hchoices with rfl | hlarge
      · norm_num [weight]
      · exact step_ge (by decide : 2 ≤ 123) hlarge hup (by norm_num [weight])
    by_cases h61 : c = 61
    · subst c
      have hchoices := small_predecessors (c := 61) (t := 487) (fun x => 487 ≤ x)
        hp' (fun _ h => h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      exact step_ge (by decide : 2 ≤ 487) hchoices hup (by norm_num [weight])
    by_cases h127 : c = 127
    · subst c
      have hge := R127 hp' hd
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := (hN r hrN).2.1; omega
          else hmin r hr hr2 hrN hrd)
      exact step_ge (t := 32257) (by decide) hge hup (by norm_num [weight])
    exact False.elim (hchanged (by simp [weight, h3, h5c, h7, h31, h61, h127]))
  · norm_num [weight]
  · norm_num [weight]

end FermatNo139

/- With binary exponent at least twelve and the sparse exceptional-set bound,
the unique ordinary prime supplying five is either nineteen or seventy-nine. -/
namespace FermatTwoSuppliers
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem candidates {w : ℕ} (prime : w.Prime) (small : w<661)
    (r3 : w%3=1) (five : 5∣w+1) (square : ¬25∣w+1) :
    w=19 ∨ w=79 ∨ w=109 ∨ w=139 ∨ w=229 ∨ w=379 ∨ w=409 ∨ w=439 ∨ w=619 := by
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  let k := w / 30
  let r := w % 30
  have rlt : r<30 := Nat.mod_lt _ (by decide)
  have wkr : w=30*k+r := (Nat.div_add_mod w 30).symm
  have rem : r=19 := by interval_cases r <;> omega
  have cap : k≤21 := by omega
  rw [rem] at wkr
  generalize hk : k=j at wkr cap
  interval_cases j <;> norm_num at wkr <;> subst w <;>
    first | (norm_num; done) | (norm_num at prime; done) | exact False.elim (square (by decide))

theorem force_two {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3≤z)
    (hK : ∀ c : ℕ, c.Prime → c∣K → c∈N)
    (hKK : K≤K' ∧ (K' : ℚ)/K *
      ∏ z∈N, ((z : ℚ)/((z : ℚ)-2-(N.card : ℚ))) ≤ 2101/2097)
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p))
    (hm : 12 ≤ m) : (19∈P ∨ 79∈P) ∧ ¬(19∈P ∧ 79∈P) := by
  have ten : 10 ≤ m := by omega
  have h5 := FermatFiveSupplier.five_in_balance hP hN hK hKK E ten
  obtain ⟨mem,_,uni,_,_,_,_,_⟩ := facts hP hK E
  have below {t : ℕ} (ht : t<128) : t∉N := small_notMem hN ht
  have h3 := mem 3 (by decide) (by decide) (below (by decide)) 5 h5 (by decide)
  obtain ⟨w,mw,dw,_,rem,square⟩ := FermatFiveBound.five_has_small_supplier hP hN hK hKK E ten h5
  have only : ∀ v∈P, 5∣v+1 → v=w := fun v mv d =>
    uni 5 (by decide) (by decide) (below (by decide)) v mv w mw d dw
  have fourteen : 415≤w → 13∈P := by
    intro ge
    by_contra h13
    exact FermatFiveBound.case_ii hP hN hK hKK E ten h5
      (fun v mv d => (only v mv d).symm ▸ ge) h13
  have cap : w<661 := by
    by_contra! ge
    have m13 := fourteen (by omega)
    have m7 := mem 7 (by decide) (by decide) (below (by decide)) 13 m13 (by decide)
    have n103 := FermatFiveSharp.exclude_thirteen_and_103 hP hN hK hKK E hm h5 m13
    exact FermatFiveBound.case_iii hP hN hK hKK E ten h5
      (fun v mv d => (only v mv d).symm ▸ ge) m7 m13 n103
  have ban {t : ℕ} (tp : t.Prime) (t2 : t≠2) (sm : t<128)
      (t5 : t≠5) (d3 : 3∣t+1) (dt : t∣w+1) : False := by
    have mt := mem t tp t2 (below sm) w mw dt
    exact t5 (uni 3 (by decide) (by decide) (below (by decide)) t mt 5 h5 d3 (by decide))
  refine ⟨?_,fun both => (by decide : (19:ℕ)≠79)
    (uni 5 (by decide) (by decide) (below (by decide)) 19 both.1 79 both.2 (by decide) (by decide))⟩
  rcases candidates (hP w mw).1 cap rem dw square with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl mw
  · exact Or.inr mw
  · exact (ban (t:=11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact (FermatNo139.exclude_139 hP hN hK hKK E ten mw).elim
  · exact (ban (t:=23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · have m19 := mem 19 (by decide) (by decide) (below (by decide)) 379 mw (by decide)
    exact Or.inl m19
  · exact (ban (t:=41) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact (ban (t:=11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · have m13 := fourteen (by decide)
    have m7 := mem 7 (by decide) (by decide) (below (by decide)) 13 m13 (by decide)
    have m31 := mem 31 (by decide) (by decide) (below (by decide)) 619 mw (by decide)
    let T : Finset ℕ := {3,5,7,13,31,619}
    have sub : T⊆P := by
      intro x hx
      simp only [T,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have less := S_abund hP (K_pos hN hK) hKK.1 E sub
    have num : (∏x∈T,(x+1))=4*6*8*14*32*620 := by dsimp [T]; decide
    have den : (∏x∈T,x)=3*5*7*13*31*619 := by dsimp [T]; decide
    rw [num,den] at less
    omega
end FermatTwoSuppliers

/- Lift the ordinary-prime calculation to unitary perfect integers.
The extraction of the normalized sparse balance follows @adammcarter. -/
namespace FermatSupplyPair
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem exact_pair {n : ℕ} {N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1)
    (ha : 12 ≤ padicValNat 2 n) :
    (∃ w∈n.primeFactors.erase 2, (w=19 ∨ w=79) ∧ n.factorization w=1 ∧ 5∣w+1) ∧
    ¬(19∈n.primeFactors ∧ 79∈n.primeFactors) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hm : 12 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have E := kernel_balance h h2 hs
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  obtain ⟨alt,disjoint⟩ := FermatTwoSuppliers.force_two hP hN hK ⟨hK1,hK2⟩ E hm
  have small {r : ℕ} (lt : r<128) : r∉N := small_notMem hN lt
  refine ⟨?_,?_⟩
  · rcases alt with m|m
    · obtain ⟨mem,no⟩ := Finset.mem_filter.mp m
      exact ⟨19,mem,Or.inl rfl,hs _ (Finset.mem_of_mem_erase mem) (by decide) no,by decide⟩
    · obtain ⟨mem,no⟩ := Finset.mem_filter.mp m
      exact ⟨79,mem,Or.inr rfl,hs _ (Finset.mem_of_mem_erase mem) (by decide) no,by decide⟩
  · intro both
    exact disjoint ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,both.1⟩,small (by decide)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,both.2⟩,small (by decide)⟩⟩

end FermatSupplyPair
