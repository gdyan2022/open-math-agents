import OMAReductions.R_oeis_a187679_R1
import Mathlib

namespace GridCoverProof

open OMA.S_oeis_a187679

private def shift (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + 1, q.2 + 1)

private def refl (m : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (m - q.1, m - q.2)

private lemma mem_seg_of_weights {u v z : ℝ × ℝ} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : a * u.1 + b * v.1 = z.1) (hy : a * u.2 + b * v.2 = z.2) :
    z ∈ segment ℝ u v := by
  refine ⟨a, b, ha, hb, hab, ?_⟩
  ext <;> simp [hx, hy]

private lemma shift_mem_segment {u v z : ℝ × ℝ} (hz : z ∈ segment ℝ u v) :
    shift z ∈ segment ℝ (shift u) (shift v) := by
  rcases hz with ⟨a, b, ha, hb, hab, heq⟩
  have hx : a * u.1 + b * v.1 = z.1 := by simpa using congr_arg Prod.fst heq
  have hy : a * u.2 + b * v.2 = z.2 := by simpa using congr_arg Prod.snd heq
  refine mem_seg_of_weights a b ha hb hab ?_ ?_
  · dsimp [shift]; linear_combination hx + hab
  · dsimp [shift]; linear_combination hy + hab

private lemma refl_mem_segment (m : ℝ) {u v z : ℝ × ℝ} (hz : z ∈ segment ℝ u v) :
    refl m z ∈ segment ℝ (refl m u) (refl m v) := by
  rcases hz with ⟨a, b, ha, hb, hab, heq⟩
  have hx : a * u.1 + b * v.1 = z.1 := by simpa using congr_arg Prod.fst heq
  have hy : a * u.2 + b * v.2 = z.2 := by simpa using congr_arg Prod.snd heq
  refine mem_seg_of_weights a b ha hb hab ?_ ?_
  · dsimp [refl]; linear_combination m * hab - hx
  · dsimp [refl]; linear_combination m * hab - hy

private def p0 (s : Fin 5) : ℝ × ℝ :=
  match s.1 with
  | 0 => (0, 2)
  | 1 => (2, 0)
  | 2 => (-1, 0)
  | 3 => (2, 3)
  | _ => (2, -1)

private lemma cover_base :
    p0 (Fin.last 4) = (((0 : ℕ) : ℝ) + 2, -1) ∧
    ∀ i j : ℕ, i < 3 → j < 3 →
      ∃ t : Fin 4, ((i : ℝ), (j : ℝ)) ∈ segment ℝ (p0 t.castSucc) (p0 t.succ) := by
  refine ⟨by ext <;> norm_num [p0], ?_⟩
  intro i j hi hj
  interval_cases i <;> interval_cases j
  · refine ⟨1, mem_seg_of_weights (1 / 3) (2 / 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [p0]) (by norm_num [p0])⟩
  · refine ⟨2, mem_seg_of_weights (2 / 3) (1 / 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [p0]) (by norm_num [p0])⟩
  · refine ⟨0, mem_seg_of_weights 1 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [p0]) (by norm_num [p0])⟩
  · refine ⟨1, mem_seg_of_weights (2 / 3) (1 / 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [p0]) (by norm_num [p0])⟩
  · refine ⟨0, mem_seg_of_weights (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [p0]) (by norm_num [p0])⟩
  · refine ⟨2, mem_seg_of_weights (1 / 3) (2 / 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [p0]) (by norm_num [p0])⟩
  · refine ⟨0, mem_seg_of_weights 0 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [p0]) (by norm_num [p0])⟩
  · refine ⟨3, mem_seg_of_weights (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [p0]) (by norm_num [p0])⟩
  · refine ⟨3, mem_seg_of_weights (3 / 4) (1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [p0]) (by norm_num [p0])⟩

private lemma cover_invariant (d : ℕ) :
    ∃ p : Fin (2 * d + 5) → ℝ × ℝ,
      p (Fin.last (2 * d + 4)) = ((d : ℝ) + 2, -1) ∧
      ∀ i j : ℕ, i < d + 3 → j < d + 3 →
        ∃ t : Fin (2 * d + 4),
          ((i : ℝ), (j : ℝ)) ∈ segment ℝ (p t.castSucc) (p t.succ) := by
  induction d with
  | zero =>
    exact ⟨p0, cover_base.1, cover_base.2⟩
  | succ d ih =>
    obtain ⟨p, hp_last, hp_cov⟩ := ih
    let m : ℕ := d + 3
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let q : Fin (2 * (d + 1) + 5) → ℝ × ℝ := fun s =>
      if hs : s.1 < 2 * d + 5 then shift (p ⟨s.1, hs⟩)
      else if s.1 = 2 * d + 5 then (0, 0)
      else (0, (m : ℝ) + 1)
    have hq_lt : ∀ {s : Fin (2 * (d + 1) + 5)} (hs : s.1 < 2 * d + 5),
        q s = shift (p ⟨s.1, hs⟩) := fun hs => dif_pos hs
    have hq_eq : ∀ {s : Fin (2 * (d + 1) + 5)}, s.1 = 2 * d + 5 → q s = (0, 0) := by
      intro s heq
      change (if hs : s.1 < 2 * d + 5 then shift (p ⟨s.1, hs⟩)
        else if s.1 = 2 * d + 5 then (0, 0) else (0, (m : ℝ) + 1)) = (0, 0)
      rw [dif_neg (by omega), if_pos heq]
    have hq_gt : ∀ {s : Fin (2 * (d + 1) + 5)}, 2 * d + 5 < s.1 → q s = (0, (m : ℝ) + 1) := by
      intro s hgt
      change (if hs : s.1 < 2 * d + 5 then shift (p ⟨s.1, hs⟩)
        else if s.1 = 2 * d + 5 then (0, 0) else (0, (m : ℝ) + 1)) = (0, (m : ℝ) + 1)
      rw [dif_neg (by omega), if_neg (by omega)]
    have hq_cov : ∀ u v : ℕ, u ≤ m → v ≤ m →
        ∃ t : Fin (2 * (d + 1) + 4),
          ((u : ℝ), (v : ℝ)) ∈ segment ℝ (q t.castSucc) (q t.succ) := by
      intro u v hu hv
      by_cases hv0 : v = 0
      · subst hv0
        let t₁ : Fin (2 * (d + 1) + 4) := ⟨2 * d + 4, by omega⟩
        have hq1 : q t₁.castSucc = ((m : ℝ), 0) := by
          have hs : t₁.castSucc.1 < 2 * d + 5 := by dsimp [t₁]; omega
          have hfin : (⟨t₁.castSucc.1, hs⟩ : Fin (2 * d + 5)) = Fin.last (2 * d + 4) := by
            ext; rfl
          rw [hq_lt hs, hfin, hp_last]
          dsimp [shift, m]
          ext <;> push_cast <;> ring
        have hq2 : q t₁.succ = (0, 0) := hq_eq rfl
        refine ⟨t₁, ?_⟩
        rw [hq1, hq2]
        have hu_r : (u : ℝ) ≤ m := by exact_mod_cast hu
        have ha_nn : 0 ≤ (u : ℝ) / m := by positivity
        have hb_nn : 0 ≤ 1 - (u : ℝ) / m := by
          rw [sub_nonneg, div_le_one hm_pos]
          exact hu_r
        refine mem_seg_of_weights ((u : ℝ) / m) (1 - (u : ℝ) / m)
          ha_nn hb_nn (by ring) ?_ (by ring)
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
        ring
      · by_cases hu0 : u = 0
        · subst hu0
          let t₂ : Fin (2 * (d + 1) + 4) := ⟨2 * d + 5, by omega⟩
          have hq1 : q t₂.castSucc = (0, 0) := hq_eq rfl
          have hq2 : q t₂.succ = (0, (m : ℝ) + 1) := hq_gt (by dsimp [t₂]; omega)
          refine ⟨t₂, ?_⟩
          rw [hq1, hq2]
          have hv_r : (v : ℝ) ≤ (m : ℝ) + 1 := by
            have : (v : ℝ) ≤ m := by exact_mod_cast hv
            linarith
          have hb_nn : 0 ≤ (v : ℝ) / ((m : ℝ) + 1) := by positivity
          have ha_nn : 0 ≤ 1 - (v : ℝ) / ((m : ℝ) + 1) := by
            rw [sub_nonneg, div_le_one hm1_pos]
            exact hv_r
          refine mem_seg_of_weights (1 - (v : ℝ) / ((m : ℝ) + 1))
            ((v : ℝ) / ((m : ℝ) + 1)) ha_nn hb_nn (by ring) (by ring) ?_
          have hm1_ne : (m : ℝ) + 1 ≠ 0 := hm1_pos.ne'
          field_simp
          ring
        · have hu1 : 1 ≤ u := by omega
          have hv1 : 1 ≤ v := by omega
          obtain ⟨t, ht⟩ := hp_cov (u - 1) (v - 1) (by omega) (by omega)
          let t' : Fin (2 * (d + 1) + 4) := ⟨t.1, by omega⟩
          have hq1 : q t'.castSucc = shift (p t.castSucc) := by
            have hs : t'.castSucc.1 < 2 * d + 5 := by dsimp [t']; omega
            have hfin : (⟨t'.castSucc.1, hs⟩ : Fin (2 * d + 5)) = t.castSucc := by
              ext; rfl
            rw [hq_lt hs, hfin]
          have hq2 : q t'.succ = shift (p t.succ) := by
            have hs : t'.succ.1 < 2 * d + 5 := by dsimp [t']; omega
            have hfin : (⟨t'.succ.1, hs⟩ : Fin (2 * d + 5)) = t.succ := by
              ext; rfl
            rw [hq_lt hs, hfin]
          refine ⟨t', ?_⟩
          rw [hq1, hq2]
          have hsh := shift_mem_segment ht
          have hpt : shift (((u - 1 : ℕ) : ℝ), ((v - 1 : ℕ) : ℝ)) = ((u : ℝ), (v : ℝ)) := by
            dsimp [shift]
            rw [Nat.cast_sub hu1, Nat.cast_sub hv1]
            ext <;> ring
          rwa [hpt] at hsh
    let p' : Fin (2 * (d + 1) + 5) → ℝ × ℝ := fun s => refl (m : ℝ) (q s)
    refine ⟨p', ?_, ?_⟩
    · have hqlast : q (Fin.last (2 * (d + 1) + 4)) = (0, (m : ℝ) + 1) :=
        hq_gt (by simp; omega)
      dsimp [p']
      rw [hqlast]
      dsimp [refl, m]
      ext <;> push_cast <;> ring
    · intro i j hi hj
      have him : i ≤ m := by omega
      have hjm : j ≤ m := by omega
      obtain ⟨t, ht⟩ := hq_cov (m - i) (m - j) (by omega) (by omega)
      refine ⟨t, ?_⟩
      have href := refl_mem_segment (m : ℝ) ht
      have hpt : refl (m : ℝ) (((m - i : ℕ) : ℝ), ((m - j : ℕ) : ℝ)) =
          ((i : ℝ), (j : ℝ)) := by
        dsimp [refl]
        rw [Nat.cast_sub him, Nat.cast_sub hjm]
        ext <;> ring
      rwa [hpt] at href

theorem prove_H1 : OMA.R_oeis_a187679_R1.H1 := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 3 := ⟨n - 3, by omega⟩
  have hk : 2 * (d + 3) - 2 = 2 * d + 4 := by omega
  change Coverable (d + 3) (2 * (d + 3) - 2)
  rw [hk]
  obtain ⟨p, _, hp_cov⟩ := cover_invariant d
  exact ⟨p, fun i j => hp_cov i.1 j.1 i.2 j.2⟩

end GridCoverProof

theorem OMA.solution : OMA.R_oeis_a187679_R1.H1 :=
  GridCoverProof.prove_H1
