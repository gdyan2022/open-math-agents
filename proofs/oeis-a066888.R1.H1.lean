import OMAReductions.R_oeis_a066888_R1

-- Step oeis-a066888.R1.H1: the finite range 0 < n <= 40.
-- For each n an explicit prime p with T n < p <= T (n + 1) is given.

lemma OMA_a066888_pos_of_witness (n p : ℕ) (hp : p.Prime) (h1 : OMA.S_oeis_a066888.T n < p)
    (h2 : p ≤ OMA.S_oeis_a066888.T (n + 1)) : 0 < OMA.S_oeis_a066888.a n := by
  unfold OMA.S_oeis_a066888.a
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hp⟩⟩

theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n h40 h0
  interval_cases n
  · exact OMA_a066888_pos_of_witness _ 2 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 5 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 7 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 11 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 17 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 23 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 29 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 37 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 47 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 59 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 67 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 79 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 97 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 107 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 127 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 137 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 157 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 173 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 191 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 211 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 233 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 257 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 277 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 307 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 331 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 353 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 379 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 409 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 439 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 467 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 499 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 541 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 563 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 599 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 631 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 673 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 709 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 743 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 787 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
  · exact OMA_a066888_pos_of_witness _ 821 (by norm_num) (by norm_num [OMA.S_oeis_a066888.T]) (by norm_num [OMA.S_oeis_a066888.T])
