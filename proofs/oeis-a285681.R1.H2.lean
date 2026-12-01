import OMAReductions.R_oeis_a285681_R1
import Mathlib

namespace OeisA285681H2

open OMA.S_oeis_a285681 OMA.R_oeis_a285681_R1

-- Section 1: Prefix Stabilization of fib and {0, 1}-Bound on fw

lemma sig_append : ∀ l₁ l₂ : List ℕ, sig (l₁ ++ l₂) = sig l₁ ++ sig l₂
  | [], _ => rfl
  | 0 :: l, l₂ => by simp [sig, sig_append l l₂]
  | (_ + 1) :: l, l₂ => by simp [sig, sig_append l l₂]

lemma fib_prefix : ∀ n : ℕ, fib n <+: fib (n + 1)
  | 0 => ⟨[1], rfl⟩
  | n + 1 => by
    obtain ⟨t, ht⟩ := fib_prefix n
    refine ⟨sig t, ?_⟩
    change sig (fib n) ++ sig t = sig (fib (n + 1))
    rw [← sig_append, ht]

lemma fib_prefix_le : ∀ {m n : ℕ}, m ≤ n → fib m <+: fib n
  | m, 0, h => by
    have hm : m = 0 := by omega
    subst hm
    exact List.prefix_refl _
  | m, k + 1, h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact List.prefix_refl _
    · exact (fib_prefix_le (by omega : m ≤ k)).trans (fib_prefix k)

lemma fib_head : ∀ n : ℕ, ∃ t : List ℕ, fib n = 0 :: t
  | 0 => ⟨[], rfl⟩
  | n + 1 => by
    obtain ⟨t, ht⟩ := fib_head n
    exact ⟨1 :: sig t, by simp [fib, ht, sig]⟩

lemma sig_len_le : ∀ l : List ℕ, l.length ≤ (sig l).length
  | [] => by simp [sig]
  | 0 :: l => by have := sig_len_le l; simp [sig]; omega
  | (_ + 1) :: l => by have := sig_len_le l; simp [sig]; omega

lemma fib_length : ∀ n : ℕ, n + 1 ≤ (fib n).length
  | 0 => by simp [fib]
  | n + 1 => by
    obtain ⟨t, ht⟩ := fib_head n
    have hlen := fib_length n
    rw [ht] at hlen
    have hsig := sig_len_le t
    simp only [fib, ht, sig, List.length_cons] at hlen ⊢
    omega

lemma fw_eq_fib {i n : ℕ} (h : i < n) : fw i = (fib n).getD i 0 := by
  obtain ⟨t, ht⟩ := fib_prefix_le (by omega : i + 1 ≤ n)
  have hlen : i < (fib (i + 1)).length := by
    have := fib_length (i + 1)
    omega
  unfold fw
  rw [← ht, List.getD_append _ _ 0 i hlen]

lemma sig_zero_or_one : ∀ (l : List ℕ) (i : ℕ), (sig l).getD i 0 = 0 ∨ (sig l).getD i 0 = 1
  | [], _ => Or.inl (by simp [sig])
  | 0 :: _, 0 => Or.inl rfl
  | 0 :: _, 1 => Or.inr rfl
  | 0 :: l, i + 2 => sig_zero_or_one l i
  | (_ + 1) :: _, 0 => Or.inl rfl
  | (_ + 1) :: l, i + 1 => sig_zero_or_one l i

lemma fw_zero_or_one (i : ℕ) : fw i = 0 ∨ fw i = 1 :=
  sig_zero_or_one (fib i) i

-- Section 2: Forbidden Factors 11 and 10101 in fw

lemma sig_get0 : ∀ l : List ℕ, (sig l).getD 0 0 = 0
  | [] => rfl
  | 0 :: _ => rfl
  | (_ + 1) :: _ => rfl

lemma sig_no_11 : ∀ (l : List ℕ) (i : ℕ),
    ¬ ((sig l).getD i 0 = 1 ∧ (sig l).getD (i + 1) 0 = 1)
  | [], i, h => by simp [sig] at h
  | 0 :: _, 0, h => by simp [sig] at h
  | 0 :: l, 1, h => by
    have hm : (sig l).getD 0 0 = 1 := h.2
    rw [sig_get0 l] at hm
    omega
  | 0 :: l, i + 2, h => sig_no_11 l i h
  | (_ + 1) :: _, 0, h => by simp [sig] at h
  | (_ + 1) :: l, i + 1, h => sig_no_11 l i h

lemma fw_no_11 (i : ℕ) (h1 : fw i = 1) : fw (i + 1) = 0 := by
  have hi0 : fw i = (sig (fib (i + 1))).getD i 0 := fw_eq_fib (n := i + 2) (by omega)
  have hi1 : fw (i + 1) = (sig (fib (i + 1))).getD (i + 1) 0 := rfl
  rcases fw_zero_or_one (i + 1) with h0 | h1'
  · exact h0
  · exfalso
    apply sig_no_11 (fib (i + 1)) i
    exact ⟨hi0 ▸ h1, hi1 ▸ h1'⟩

def L (u : List ℕ) : List ℕ :=
  sig (sig (sig u))

lemma L_get0 : ∀ u : List ℕ, (L u).getD 0 0 = 0
  | [] => rfl
  | 0 :: _ => rfl
  | (_ + 1) :: _ => rfl

lemma L_get3 : ∀ u : List ℕ, (L u).getD 3 0 = 0
  | [] => rfl
  | 0 :: _ => rfl
  | (_ + 1) :: u => L_get0 u

lemma L_no_10101 : ∀ (u : List ℕ) (i : ℕ),
    ¬ ((L u).getD i 0 = 1 ∧ (L u).getD (i + 1) 0 = 0 ∧
      (L u).getD (i + 2) 0 = 1 ∧ (L u).getD (i + 3) 0 = 0 ∧
      (L u).getD (i + 4) 0 = 1)
  | [], i, h => by simp [L, sig] at h
  | 0 :: _, 0, h => by simp [L, sig] at h
  | 0 :: _, 1, h => by simp [L, sig] at h
  | 0 :: _, 2, h => by simp [L, sig] at h
  | 0 :: _, 3, h => by simp [L, sig] at h
  | 0 :: u, 4, h => by
    have h3 : (L (0 :: u)).getD 8 0 = (L u).getD 3 0 := rfl
    rw [h3, L_get3 u] at h
    omega
  | 0 :: u, j + 5, h => L_no_10101 u j h
  | (_ + 1) :: _, 0, h => by simp [L, sig] at h
  | (_ + 1) :: u, 1, h => by
    have h0 : (L ((0 + 1) :: u)).getD 3 0 = (L u).getD 0 0 := rfl
    have hm : (L u).getD 0 0 = 1 := h.2.2.1
    rw [L_get0 u] at hm
    omega
  | (_ + 1) :: _, 2, h => by simp [L, sig] at h
  | (_ + 1) :: u, j + 3, h => L_no_10101 u j h

lemma fw_no_10101 (i : ℕ) :
    ¬ (fw i = 1 ∧ fw (i + 1) = 0 ∧ fw (i + 2) = 1 ∧ fw (i + 3) = 0 ∧ fw (i + 4) = 1) := by
  intro h
  have e0 : fw i = (L (fib (i + 2))).getD i 0 := fw_eq_fib (n := i + 5) (by omega)
  have e1 : fw (i + 1) = (L (fib (i + 2))).getD (i + 1) 0 := fw_eq_fib (n := i + 5) (by omega)
  have e2 : fw (i + 2) = (L (fib (i + 2))).getD (i + 2) 0 := fw_eq_fib (n := i + 5) (by omega)
  have e3 : fw (i + 3) = (L (fib (i + 2))).getD (i + 3) 0 := fw_eq_fib (n := i + 5) (by omega)
  have e4 : fw (i + 4) = (L (fib (i + 2))).getD (i + 4) 0 := rfl
  exact L_no_10101 (fib (i + 2)) i
    ⟨e0 ▸ h.1, e1 ▸ h.2.1, e2 ▸ h.2.2.1, e3 ▸ h.2.2.2.1, e4 ▸ h.2.2.2.2⟩

-- Section 3: Consecutive Zeros in w and Gap Bound for a

lemma w_of_fw_zero {k : ℕ} (h0 : fw (pos k) = 0) : w k = 0 := by
  unfold w
  split_ifs with h4
  · exfalso; linarith [h4.1]
  · exact h0

lemma w_zero_or_succ_zero (k : ℕ) : w k = 0 ∨ w (k + 1) = 0 := by
  by_cases h4 : fw (pos k) = 1 ∧ fw (pos k + 1) = 0 ∧ fw (pos k + 2) = 1 ∧ fw (pos k + 3) = 0
  · right
    have hpos : pos (k + 1) = pos k + 4 := by simp [pos, h4]
    rcases fw_zero_or_one (pos k + 4) with hz | ho
    · exact w_of_fw_zero (by rw [hpos]; exact hz)
    · exfalso
      exact fw_no_10101 (pos k) ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, ho⟩
  · have hw_eq : w k = fw (pos k) := by simp [w, h4]
    have hpos : pos (k + 1) = pos k + 1 := by simp [pos, h4]
    rcases fw_zero_or_one (pos k) with hz | ho
    · left; rw [hw_eq, hz]
    · right
      have hz1 : fw (pos k + 1) = 0 := fw_no_11 (pos k) ho
      exact w_of_fw_zero (by rw [hpos]; exact hz1)

lemma infinite_zeros : {k : ℕ | w k = 0}.Infinite := by
  intro hfin
  let M : ℕ := hfin.toFinset.sup id + 1
  rcases w_zero_or_succ_zero M with hM | hM1
  · have hmem : M ∈ hfin.toFinset := hfin.mem_toFinset.mpr hM
    have hle : M ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  · have hmem : M + 1 ∈ hfin.toFinset := hfin.mem_toFinset.mpr hM1
    have hle : M + 1 ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega

theorem prove_H2 : OMA.R_oeis_a285681_R1.H2 := by
  dsimp only [OMA.R_oeis_a285681_R1.H2]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  unfold a
  simp only [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
  let p : ℕ → Prop := fun k => w k = 0
  have hInf : (Set.ofPred p).Infinite := infinite_zeros
  let x : ℕ := Nat.nth p m
  let y : ℕ := Nat.nth p (m + 1)
  change (y + 1) - (x + 1) = 1 ∨ (y + 1) - (x + 1) = 2
  have hlt : x < y := (Nat.nth_lt_nth hInf).mpr (Nat.lt_succ_self m)
  have hle : y ≤ x + 2 := by
    by_contra hgt
    rcases w_zero_or_succ_zero (x + 1) with h1 | h2
    · have := Nat.le_nth_of_lt_nth_succ (p := p) (by omega : x + 1 < y) h1
      change x + 1 ≤ x at this
      omega
    · have := Nat.le_nth_of_lt_nth_succ (p := p) (by omega : x + 2 < y) h2
      change x + 2 ≤ x at this
      omega
  omega


end OeisA285681H2

theorem OMA.solution : OMA.R_oeis_a285681_R1.H2 :=
  OeisA285681H2.prove_H2
