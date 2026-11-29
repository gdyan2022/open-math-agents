import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R2

/-!
# Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1

Through a center `p`, at most one line of `A` is vertical (two lines through `p` that both meet
another point with the same first coordinate coincide). Dropping it keeps at least
`τ * |S| - 1 ≥ (τ / 2) * |S|` lines once `τ * |S| ≥ 2`, which holds for `|S| ≥ ⌈2 / τ⌉`.
-/

open EuclideanGeometry MvPolynomial
open scoped Classical

lemma OMA.line_eq_pair {a b p x : ℝ²} (hab : a ≠ b) (hp : p ∈ affineSpan ℝ {a, b})
    (hx : x ∈ affineSpan ℝ {a, b}) (hpx : p ≠ x) :
    affineSpan ℝ {a, b} = affineSpan ℝ {p, x} := by
  have hle : affineSpan ℝ {p, x} ≤ affineSpan ℝ {a, b} :=
    affineSpan_pair_le_of_mem_of_mem hp hx
  symm
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ _ hle
  · apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpx), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  · exact ⟨p, mem_affineSpan ℝ (by simp)⟩

lemma OMA.vert_mem {p x y : ℝ²} (hx0 : x 0 = p 0) (hxp : x ≠ p) (hy0 : y 0 = p 0) :
    y ∈ affineSpan ℝ {p, x} := by
  have h1 : x 1 ≠ p 1 := by
    intro h; apply hxp; ext i; fin_cases i <;> simp [hx0, h]
  have h2 : x 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1
  convert AffineMap.lineMap_mem_affineSpan_pair ((y 1 - p 1) / (x 1 - p 1)) p x using 1
  ext i; fin_cases i
  · simp [AffineMap.lineMap_apply, hx0, hy0]
  · simp [AffineMap.lineMap_apply]
    field_simp
    ring

lemma OMA.vertical_unique {p : ℝ²} {S : Set ℝ²} {L₁ L₂ : AffineSubspace ℝ ℝ²}
    (h₁ : p ∈ L₁) (h₂ : p ∈ L₂) (hL₁ : L₁ ∈ linesWithPointsFor 4 S)
    (hL₂ : L₂ ∈ linesWithPointsFor 4 S)
    (hv₁ : ¬ ∀ x ∈ L₁, x ≠ p → x 0 ≠ p 0) (hv₂ : ¬ ∀ x ∈ L₂, x ≠ p → x 0 ≠ p 0) :
    L₁ = L₂ := by
  push Not at hv₁ hv₂
  obtain ⟨x₁, hx₁, hx₁p, hx₁0⟩ := hv₁
  obtain ⟨x₂, hx₂, hx₂p, hx₂0⟩ := hv₂
  obtain ⟨⟨a₁, -, b₁, -, hab₁, rfl⟩, -⟩ := hL₁
  obtain ⟨⟨a₂, -, b₂, -, hab₂, rfl⟩, -⟩ := hL₂
  rw [OMA.line_eq_pair hab₁ h₁ hx₁ hx₁p.symm, OMA.line_eq_pair hab₂ h₂ hx₂ hx₂p.symm]
  have hm : x₂ ∈ affineSpan ℝ {p, x₁} := OMA.vert_mem hx₁0 hx₁p hx₂0
  rw [OMA.line_eq_pair hx₁p.symm (mem_affineSpan ℝ (by simp)) hm hx₂p.symm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro τ hτ
  refine ⟨⌈2 / τ⌉₊, ?_⟩
  intro S T hN hT F hA p hp
  obtain ⟨A, hAc, hAL⟩ := hA p hp
  refine ⟨A.filter (fun L => ∀ x ∈ L, x ≠ p → x 0 ≠ p 0), ?_, ?_⟩
  · have hone : (A.filter (fun L => ¬ ∀ x ∈ L, x ≠ p → x 0 ≠ p 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro L₁ hL₁ L₂ hL₂
      rw [Finset.mem_filter] at hL₁ hL₂
      exact OMA.vertical_unique (hAL _ hL₁.1).1 (hAL _ hL₂.1).1 (hAL _ hL₁.1).2.1
        (hAL _ hL₂.1).2.1 hL₁.2 hL₂.2
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := A) (fun L : AffineSubspace ℝ ℝ² => ∀ x ∈ L, x ≠ p → x 0 ≠ p 0)
    have hcast : (A.card : ℝ) ≤ (A.filter (fun L => ∀ x ∈ L, x ≠ p → x 0 ≠ p 0)).card + 1 := by
      have : A.card ≤ (A.filter (fun L => ∀ x ∈ L, x ≠ p → x 0 ≠ p 0)).card + 1 := by omega
      exact_mod_cast this
    have h2 : 2 ≤ τ * S.card := by
      have h3 : 2 / τ ≤ (S.card : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hN)
      rw [div_le_iff₀ hτ] at h3
      linarith
    linarith
  · intro L hL
    rw [Finset.mem_filter] at hL
    exact ⟨(hAL L hL.1).1, (hAL L hL.1).2.1, (hAL L hL.1).2.2, hL.2⟩
