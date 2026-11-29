import OMAReductions.R_oeis_a100949_R1

-- Step oeis-a100949.R1.H1: hypothesis H1 of reduction oeis-a100949.R1 (the finite range 10 < n <= 50).
-- For each n an explicit prime p < n with n - p = q * r, q and r prime, is given.

lemma OMA_a100949_pos_of_witness (n p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpn : p < n) (h : n - p = q * r) : 0 < OMA.S_oeis_a100949.a n := by
  unfold OMA.S_oeis_a100949.a
  apply Finset.card_pos.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn, hp, ?_⟩⟩
  show ArithmeticFunction.cardFactors (n - p) = 2
  rw [h, ArithmeticFunction.cardFactors_mul hq.ne_zero hr.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hq, ArithmeticFunction.cardFactors_apply_prime hr]

theorem OMA.solution : OMA.R_oeis_a100949_R1.H1 := by
  intro n h50 h10
  interval_cases n
  · exact OMA_a100949_pos_of_witness 11 2 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 12 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 13 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 14 5 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 15 5 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 16 2 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 17 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 18 3 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 19 5 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 20 5 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 21 7 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 22 7 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 23 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 24 2 2 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 25 3 2 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 26 5 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 27 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 28 2 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 29 3 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 30 5 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 31 5 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 32 7 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 33 7 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 34 13 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 35 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 36 2 2 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 37 2 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 38 3 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 39 5 2 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 40 2 2 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 41 2 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 42 3 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 43 5 2 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 44 5 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 45 7 2 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 46 7 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 47 13 2 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 48 2 2 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 49 3 2 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA_a100949_pos_of_witness 50 11 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
