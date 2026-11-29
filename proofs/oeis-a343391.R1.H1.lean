import OMAReductions.R_oeis_a343391_R1

-- Step oeis-a343391.R1.H1: the finite range 0 < n <= 40, by explicit witnesses (x, y, z).

lemma OMA_a343391_pos_of_witness (n x y z : ℕ) (hx : 1 ≤ x) (hx2 : x * x ≤ n) (hy : 1 ≤ y)
    (hy2 : y * y ≤ 4 * n + 3) (hz : 1 ≤ z) (hz2 : z * z * (z * z) ≤ 6 * n + 5)
    (h : x ^ 2 + y ^ 2 / 4 + z ^ 4 / 6 = n) : 0 < OMA.S_oeis_a343391.a n := by
  unfold OMA.S_oeis_a343391.a
  refine Finset.card_pos.mpr ⟨(x, y, z), Finset.mem_filter.mpr ⟨?_, h⟩⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨hx, Nat.le_sqrt.mpr hx2⟩, ⟨hy, Nat.le_sqrt.mpr hy2⟩,
    ⟨hz, Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hz2)⟩⟩

theorem OMA.solution : OMA.R_oeis_a343391_R1.H1 := by
  intro n h40 h0
  interval_cases n
  · exact OMA_a343391_pos_of_witness _ 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 2 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 3 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 8 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 2 8 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 3 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 7 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 3 8 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 10 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 2 7 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 4 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 9 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 4 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 2 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 12 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 3 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a343391_pos_of_witness _ 2 12 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
