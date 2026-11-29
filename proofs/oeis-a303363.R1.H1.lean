import OMAReductions.R_oeis_a303363_R1

-- Step oeis-a303363.R1.H1: the finite range 1 < n <= 41, by explicit witnesses (x, y, c, d).

lemma OMA_a303363_pos_of_witness (n x y c d : ℕ) (hn : n ≠ 0) (hx : x * x ≤ 2 * n) (hy : y * y ≤ 2 * n)
    (hc : 2 ^ c ≤ n) (hd : 2 ^ d ≤ n) (hxy : x ≤ y) (hcd : c ≤ d) (h2 : 2 ∣ c)
    (h : x * (x + 1) / 2 + y * (y + 1) / 2 + 2 ^ c + 2 ^ d = n) : 0 < OMA.S_oeis_a303363.a n := by
  unfold OMA.S_oeis_a303363.a
  refine Finset.card_pos.mpr ⟨(x, y, c, d), Finset.mem_filter.mpr ⟨?_, hxy, hcd, h2, h⟩⟩
  simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨Nat.le_sqrt.mpr hx, Nat.le_sqrt.mpr hy, Nat.le_log_of_pow_le one_lt_two hc,
    Nat.le_log_of_pow_le one_lt_two hd⟩

theorem OMA.solution : OMA.R_oeis_a303363_R1.H1 := by
  intro n h41 h1
  interval_cases n
  · exact OMA_a303363_pos_of_witness _ 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 1 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 1 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 3 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 1 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 1 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 4 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 1 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 4 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 5 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 1 5 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 3 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 4 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 1 4 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 6 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 4 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 7 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 1 0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 0 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 1 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 3 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 7 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a303363_pos_of_witness _ 0 6 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
