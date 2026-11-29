import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1

-- Step Erdos17.erdos_17.R1.H1.R1.H1: hypothesis H1 of reduction Erdos17.erdos_17.R1.H1.R1
-- Credit: @gdyan2022
-- H1 := ∀ i : ℕ, i ≤ 3000 →     ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

namespace OMAS1E17

def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 => Nat.blt n (d * d) || (!(Nat.beq (n % d) 0) && noDivFrom n (d + 1) fuel)

def isPr (n : ℕ) : Bool := Nat.ble 2 n && noDivFrom n 2 n

def findR (i : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | r, fuel + 1 => (isPr r && isPr (2 * i + r)) || findR i (r + 1) fuel

def allLe (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f (k + 1) && allLe f k

theorem noDivFrom_sound (n : ℕ) : ∀ fuel d, noDivFrom n d fuel = true →
    ∀ m, d ≤ m → m < d + fuel → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d _ m h1 h2; omega
  | succ k ih =>
    intro d h m h1 h2 h3 hdvd
    simp only [noDivFrom, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq] at h
    rcases h with h | ⟨hne, hrest⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact Nat.ne_of_beq_eq_false hne (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hrest m hlt (by omega) h3 hdvd

theorem isPr_sound (n : ℕ) (h : isPr n = true) : n.Prime := by
  simp only [isPr, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hle hdvd => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hle
  have : m ≤ n := le_trans (Nat.le_mul_self m) hmm
  exact noDivFrom_sound n n 2 h m hm (by omega) hmm hdvd

theorem findR_sound (i : ℕ) : ∀ fuel r, findR i r fuel = true →
    ∃ q : ℕ, q.Prime ∧ (2 * i + q).Prime := by
  intro fuel
  induction fuel with
  | zero => intro r h; simp [findR] at h
  | succ k ih =>
    intro r h
    simp only [findR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨r, isPr_sound _ h1, isPr_sound _ h2⟩
    · exact ih (r + 1) h

theorem allLe_sound (f : ℕ → Bool) : ∀ N, allLe f N = true → ∀ i ≤ N, f i = true := by
  intro N
  induction N with
  | zero => intro h i hi; simp only [allLe] at h; obtain rfl : i = 0 := by omega
            exact h
  | succ k ih =>
    intro h i hi
    simp only [allLe, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact h.1
    · exact ih h.2 i (by omega)

theorem check : allLe (fun i => findR i 2 200) 3000 = true := by decide +kernel

end OMAS1E17

theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1.H1 := fun i hi =>
  OMAS1E17.findR_sound i 200 2 (OMAS1E17.allLe_sound _ 3000 OMAS1E17.check i hi)
