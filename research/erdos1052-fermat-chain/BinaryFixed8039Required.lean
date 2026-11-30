import BinaryFixedPoolUniform
import BinaryFixedPool8039Complete

/-! Complete the fixed-partner abundance comparison by exact products,
ordinary-prime closure and the uniqueness of each ordinary supplier. -/
namespace FermatFixed8039Required
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatOrdinaryPool
open FermatFixedPool8039 (w pool)
open FermatFixedPoolActual (selected factor target)
open FermatFixedPoolForest (ratio budget)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052
  (aboveWeightWindow belowWeightWindow)
private def grid : Finset ℕ := {1,65537,1543489,4295098369,101155638593}
private def cut (d : ℕ) : ℕ := if d=1 then 40 else if d=65537 then 24 else if d=1543489 then 20 else if d=4295098369 then 8 else if d=101155638593 then 4 else 0
private def nodes : FermatPeriodIndexTools.Nodes := [(3,2,[(2,1)]),(5,2,[(2,2)]),(7,3,[(2,1),(3,1)]),(11,2,[(2,1),(5,1)]),(13,2,[(2,2),(3,1)]),(17,3,[(2,4)]),(19,2,[(2,1),(3,2)]),(29,2,[(2,2),(7,1)]),(41,6,[(2,3),(5,1)]),(43,3,[(2,1),(3,1),(7,1)]),(73,5,[(2,3),(3,2)]),(83,2,[(2,1),(41,1)]),(127,3,[(2,1),(3,2),(7,1)]),(239,7,[(2,1),(7,1),(17,1)]),(257,3,[(2,8)]),(293,2,[(2,2),(73,1)]),(431,7,[(2,1),(5,1),(43,1)]),(509,2,[(2,2),(127,1)]),(587,2,[(2,1),(293,1)]),(863,5,[(2,1),(431,1)]),(1019,2,[(2,1),(509,1)]),(1327,3,[(2,1),(3,1),(13,1),(17,1)]),(1607,5,[(2,1),(11,1),(73,1)]),(2039,7,[(2,1),(1019,1)]),(4019,2,[(2,1),(7,2),(41,1)]),(5849,3,[(2,3),(17,1),(43,1)]),(8039,11,[(2,1),(4019,1)]),(11699,2,[(2,1),(5849,1)]),(23399,17,[(2,1),(11699,1)]),(26317,6,[(2,2),(3,2),(17,1),(43,1)]),(131071,3,[(2,1),(3,1),(5,1),(17,1),(257,1)]),(524287,3,[(2,1),(3,3),(7,1),(19,1),(73,1)]),(1015423,3,[(2,1),(3,1),(83,1),(2039,1)]),(1048573,2,[(2,2),(3,3),(7,1),(19,1),(73,1)]),(3086977,53,[(2,7),(3,1),(8039,1)]),(4194271,6,[(2,1),(3,2),(5,1),(29,1),(1607,1)]),(8662657,7,[(2,7),(3,1),(17,1),(1327,1)]),(33554167,3,[(2,1),(3,1),(239,1),(23399,1)]),(67108351,6,[(2,1),(3,1),(5,2),(17,1),(26317,1)]),(197566591,6,[(2,1),(3,1),(5,1),(13,1),(587,1),(863,1)])]
private theorem known {p : ℕ} (mem : FermatPeriodIndexTools.eligible nodes p=true) : p.Prime :=
  FermatPeriodIndexTools.prime (by decide +kernel : ∀r∈nodes,FermatPeriodIndexTools.good nodes r=true) mem

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem required {n m : ℕ} (h : Branch n 1543489 m) (bad : ¬Squarefree (seed n)) : ∀p∈([131071,155383,262147,524287,197566591]:List ℕ),p∈n.primeFactors := by
  have yp := ((h.repeats 1543489).mp (by simp)).1
  have subset : grid ⊆ FermatFixedPoolActual.rectangle 65537 1543489 3 2 := by decide +kernel
  have ok := FermatFixedPoolActual.rect_ok (by norm_num1 : Nat.Prime 65537) yp 3 2
  obtain ⟨sub,hi,minX,need,clash⟩:=FermatPoolUniform.estimates (w:=w) (floor:=10000202150333) h bad (by decide)
    (by decide +kernel) (pool h) grid cut (fun d mem=>ok d (subset mem)) (by decide +kernel) (by decide +kernel)
  let X:=selected n w.pool.toFinset
  have high:=aboveWeightWindow X hi
  have low:=belowWeightWindow X w.pool sub (by decide +kernel) (by decide +kernel) 10000202150333 minX
  have forced (h1 : 131071∈X) (h2 : 155383∈X) (h3 : 262147∈X) (h4 : 524287∈X) (h5 : 197566591∈X) :
      ∀p∈([131071,155383,262147,524287,197566591]:List ℕ),p∈n.primeFactors := by
    intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact (mem_filter.mp h1).2
    · exact (mem_filter.mp h2).2
    · exact (mem_filter.mp h3).2
    · exact (mem_filter.mp h4).2
    · exact (mem_filter.mp h5).2
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact False.elim (high [63463,131071] (by simp [m63463,m131071]) (by decide) (by decide) (by decide +kernel))
    · by_cases m155383 : 155383∈X
      · exact False.elim (high [63463,155383] (by simp [m63463,m155383]) (by decide) (by decide) (by decide +kernel))
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · exact False.elim (high [63463,262147,524287] (by simp [m63463,m262147,m524287]) (by decide) (by decide) (by decide +kernel))
          · have m1015423 : 1015423∉X := fun hp=>(by decide : 1015423≠63463) (clash 1015423 hp 63463 m63463 7933 (Finset.mem_union_left _ (by decide : 7933∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
            have m1048573 : 1048573∉X := fun hp=>m524287 (need 1048573 hp 524287 (by decide) (known (by decide +kernel)) (by decide) (by decide))
            by_cases m3086977 : 3086977∈X
            · have m4194271 : 4194271∉X := fun hp=>m131071 (need 4194271 hp 131071 (by decide) (known (by decide +kernel)) (by decide) (by decide))
              have m8123383 : 8123383∉X := fun hp=>m1015423 (need 8123383 hp 1015423 (by decide) (known (by decide +kernel)) (by decide) (by decide))
              by_cases m8662657 : 8662657∈X
              · by_cases m12347911 : 12347911∈X
                · have m16777183 : 16777183∉X := fun hp=>m524287 (need 16777183 hp 524287 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                  by_cases m17325313 : 17325313∈X
                  · have m33554167 : 33554167∉X := fun hp=>m4194271 (need 33554167 hp 4194271 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                    exact False.elim (low [131071,155383,524287,1015423,1048573,4194271,8123383,16777183,33554167] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271,m8123383,m16777183,m33554167]) (by decide +kernel))
                  · exact False.elim (low [131071,155383,524287,1015423,1048573,4194271,8123383,16777183,17325313] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271,m8123383,m16777183,m17325313]) (by decide +kernel))
                · have m16777183 : 16777183∉X := fun hp=>m524287 (need 16777183 hp 524287 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                  exact False.elim (low [131071,155383,524287,1015423,1048573,4194271,8123383,12347911,16777183] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271,m8123383,m12347911,m16777183]) (by decide +kernel))
              · exact False.elim (low [131071,155383,524287,1015423,1048573,4194271,8123383,8662657] (by simp [m131071,m155383,m524287,m1015423,m1048573,m4194271,m8123383,m8662657]) (by decide +kernel))
            · have m4194271 : 4194271∉X := fun hp=>m131071 (need 4194271 hp 131071 (by decide) (known (by decide +kernel)) (by decide) (by decide))
              exact False.elim (low [131071,155383,524287,1015423,1048573,3086977,4194271] (by simp [m131071,m155383,m524287,m1015423,m1048573,m3086977,m4194271]) (by decide +kernel))
        · by_cases m524287 : 524287∈X
          · have m1015423 : 1015423∉X := fun hp=>(by decide : 1015423≠63463) (clash 1015423 hp 63463 m63463 7933 (Finset.mem_union_left _ (by decide : 7933∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
            exact False.elim (low [131071,155383,262147,1015423] (by simp [m131071,m155383,m262147,m1015423]) (by decide +kernel))
          · exact False.elim (low [131071,155383,262147,524287] (by simp [m131071,m155383,m262147,m524287]) (by decide +kernel))
  · by_cases m131071 : 131071∈X
    · by_cases m155383 : 155383∈X
      · by_cases m262147 : 262147∈X
        · by_cases m524287 : 524287∈X
          · by_cases m1015423 : 1015423∈X
            · exact False.elim (high [131071,155383,262147,524287,1015423] (by simp [m131071,m155383,m262147,m524287,m1015423]) (by decide) (by decide) (by decide +kernel))
            · by_cases m1048573 : 1048573∈X
              · exact False.elim (high [131071,155383,262147,524287,1048573] (by simp [m131071,m155383,m262147,m524287,m1048573]) (by decide) (by decide) (by decide +kernel))
              · by_cases m3086977 : 3086977∈X
                · by_cases m4194271 : 4194271∈X
                  · exact False.elim (high [131071,155383,262147,524287,3086977,4194271] (by simp [m131071,m155383,m262147,m524287,m3086977,m4194271]) (by decide) (by decide) (by decide +kernel))
                  · have m8123383 : 8123383∉X := fun hp=>m1015423 (need 8123383 hp 1015423 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                    have m8662657 : 8662657∉X := fun hp=>(by decide : 8662657≠155383) (clash 8662657 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                    by_cases m12347911 : 12347911∈X
                    · by_cases m16777183 : 16777183∈X
                      · exact False.elim (high [131071,155383,262147,524287,3086977,12347911,16777183] (by simp [m131071,m155383,m262147,m524287,m3086977,m12347911,m16777183]) (by decide) (by decide) (by decide +kernel))
                      · have m17325313 : 17325313∉X := fun hp=>m8662657 (need 17325313 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                        have m33554167 : 33554167∉X := fun hp=>m4194271 (need 33554167 hp 4194271 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                        by_cases m67108351 : 67108351∈X
                        · by_cases m98783263 : 98783263∈X
                          · exact False.elim (high [131071,155383,262147,524287,3086977,12347911,67108351,98783263] (by simp [m131071,m155383,m262147,m524287,m3086977,m12347911,m67108351,m98783263]) (by decide) (by decide) (by decide +kernel))
                          · by_cases m116916223 : 116916223∈X
                            · exact False.elim (high [131071,155383,262147,524287,3086977,12347911,67108351,116916223] (by simp [m131071,m155383,m262147,m524287,m3086977,m12347911,m67108351,m116916223]) (by decide) (by decide) (by decide +kernel))
                            · by_cases m116917561 : 116917561∈X
                              · exact False.elim (high [131071,155383,262147,524287,3086977,12347911,67108351,116917561] (by simp [m131071,m155383,m262147,m524287,m3086977,m12347911,m67108351,m116917561]) (by decide) (by decide) (by decide +kernel))
                              · by_cases m197566591 : 197566591∈X
                                · exact forced m131071 m155383 m262147 m524287 m197566591
                                · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  have m395133181 : 395133181∉X := fun hp=>m197566591 (need 395133181 hp 197566591 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  by_cases m536866807 : 536866807∈X
                                  · have m554410111 : 554410111∉X := fun hp=>(by decide : 554410111≠155383) (clash 554410111 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                    have m636452863 : 636452863∉X := fun hp=>(by decide : 636452863≠155383) (clash 636452863 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                    have m1073733343 : 1073733343∉X := fun hp=>m33554167 (need 1073733343 hp 33554167 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                    exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,98783263,116916223,116917561,197566591,277205023,395133181,554410111,636452863,1073733343] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m98783263,m116916223,m116917561,m197566591,m277205023,m395133181,m554410111,m636452863,m1073733343]) (by decide +kernel))
                                  · have m554410111 : 554410111∉X := fun hp=>(by decide : 554410111≠155383) (clash 554410111 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                    exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,98783263,116916223,116917561,197566591,277205023,395133181,536866807,554410111] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m98783263,m116916223,m116917561,m197566591,m277205023,m395133181,m536866807,m554410111]) (by decide +kernel))
                        · by_cases m98783263 : 98783263∈X
                          · by_cases m116916223 : 116916223∈X
                            · have m116917561 : 116917561∉X := fun hp=>(by decide : 116917561≠116916223) (clash 116917561 hp 116916223 m116916223 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                              by_cases m197566591 : 197566591∈X
                              · exact forced m131071 m155383 m262147 m524287 m197566591
                              · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                have m395133181 : 395133181∉X := fun hp=>m197566591 (need 395133181 hp 197566591 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                have m536866807 : 536866807∉X := fun hp=>m67108351 (need 536866807 hp 67108351 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                have m554410111 : 554410111∉X := fun hp=>(by decide : 554410111≠155383) (clash 554410111 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                have m636452863 : 636452863∉X := fun hp=>(by decide : 636452863≠155383) (clash 636452863 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                have m1073733343 : 1073733343∉X := fun hp=>m33554167 (need 1073733343 hp 33554167 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                by_cases m1073758207 : 1073758207∈X
                                · have m1108813087 : 1108813087∉X := fun hp=>(by decide : 1108813087≠116916223) (clash 1108813087 hp 116916223 m116916223 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                  by_cases m2079620083 : 2079620083∈X
                                  · have m2147477503 : 2147477503∉X := fun hp=>m1048573 (need 2147477503 hp 1048573 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                    exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116917561,197566591,277205023,395133181,536866807,554410111,636452863,1073733343,1108813087,2147477503] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m116917561,m197566591,m277205023,m395133181,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503]) (by decide +kernel))
                                  · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116917561,197566591,277205023,395133181,536866807,554410111,636452863,1073733343,1108813087,2079620083] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m116917561,m197566591,m277205023,m395133181,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2079620083]) (by decide +kernel))
                                · have m1108813087 : 1108813087∉X := fun hp=>(by decide : 1108813087≠116916223) (clash 1108813087 hp 116916223 m116916223 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                  exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116917561,197566591,277205023,395133181,536866807,554410111,636452863,1073733343,1073758207,1108813087] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m116917561,m197566591,m277205023,m395133181,m536866807,m554410111,m636452863,m1073733343,m1073758207,m1108813087]) (by decide +kernel))
                            · by_cases m116917561 : 116917561∈X
                              · by_cases m197566591 : 197566591∈X
                                · exact forced m131071 m155383 m262147 m524287 m197566591
                                · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  have m395133181 : 395133181∉X := fun hp=>m197566591 (need 395133181 hp 197566591 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  have m536866807 : 536866807∉X := fun hp=>m67108351 (need 536866807 hp 67108351 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  have m554410111 : 554410111∉X := fun hp=>(by decide : 554410111≠155383) (clash 554410111 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                  have m636452863 : 636452863∉X := fun hp=>(by decide : 636452863≠155383) (clash 636452863 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                  have m1073733343 : 1073733343∉X := fun hp=>m33554167 (need 1073733343 hp 33554167 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  by_cases m1073758207 : 1073758207∈X
                                  · have m1108813087 : 1108813087∉X := fun hp=>(by decide : 1108813087≠116917561) (clash 1108813087 hp 116917561 m116917561 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                    by_cases m2079620083 : 2079620083∈X
                                    · have m2147477503 : 2147477503∉X := fun hp=>m1048573 (need 2147477503 hp 1048573 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                      exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,197566591,277205023,395133181,536866807,554410111,636452863,1073733343,1108813087,2147477503] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m116916223,m197566591,m277205023,m395133181,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2147477503]) (by decide +kernel))
                                    · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,197566591,277205023,395133181,536866807,554410111,636452863,1073733343,1108813087,2079620083] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m116916223,m197566591,m277205023,m395133181,m536866807,m554410111,m636452863,m1073733343,m1108813087,m2079620083]) (by decide +kernel))
                                  · have m1108813087 : 1108813087∉X := fun hp=>(by decide : 1108813087≠116917561) (clash 1108813087 hp 116917561 m116917561 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                    exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,197566591,277205023,395133181,536866807,554410111,636452863,1073733343,1073758207,1108813087] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m116916223,m197566591,m277205023,m395133181,m536866807,m554410111,m636452863,m1073733343,m1073758207,m1108813087]) (by decide +kernel))
                              · by_cases m197566591 : 197566591∈X
                                · exact forced m131071 m155383 m262147 m524287 m197566591
                                · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  have m395133181 : 395133181∉X := fun hp=>m197566591 (need 395133181 hp 197566591 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,197566591,277205023,395133181] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m116916223,m116917561,m197566591,m277205023,m395133181]) (by decide +kernel))
                          · by_cases m116916223 : 116916223∈X
                            · have m116917561 : 116917561∉X := fun hp=>(by decide : 116917561≠116916223) (clash 116917561 hp 116916223 m116916223 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                              by_cases m197566591 : 197566591∈X
                              · exact forced m131071 m155383 m262147 m524287 m197566591
                              · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,98783263,116917561,197566591,277205023] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m98783263,m116917561,m197566591,m277205023]) (by decide +kernel))
                            · by_cases m116917561 : 116917561∈X
                              · by_cases m197566591 : 197566591∈X
                                · exact forced m131071 m155383 m262147 m524287 m197566591
                                · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,98783263,116916223,197566591,277205023] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m98783263,m116916223,m197566591,m277205023]) (by decide +kernel))
                              · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,98783263,116916223,116917561] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m16777183,m17325313,m33554167,m67108351,m98783263,m116916223,m116917561]) (by decide +kernel))
                    · by_cases m16777183 : 16777183∈X
                      · have m17325313 : 17325313∉X := fun hp=>m8662657 (need 17325313 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                        have m33554167 : 33554167∉X := fun hp=>m4194271 (need 33554167 hp 4194271 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                        by_cases m67108351 : 67108351∈X
                        · by_cases m98783263 : 98783263∈X
                          · by_cases m116916223 : 116916223∈X
                            · have m116917561 : 116917561∉X := fun hp=>(by decide : 116917561≠116916223) (clash 116917561 hp 116916223 m116916223 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                              by_cases m197566591 : 197566591∈X
                              · exact forced m131071 m155383 m262147 m524287 m197566591
                              · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                have m395133181 : 395133181∉X := fun hp=>m197566591 (need 395133181 hp 197566591 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                by_cases m536866807 : 536866807∈X
                                · have m554410111 : 554410111∉X := fun hp=>(by decide : 554410111≠155383) (clash 554410111 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                  exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,116917561,197566591,277205023,395133181,554410111] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m116917561,m197566591,m277205023,m395133181,m554410111]) (by decide +kernel))
                                · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,116917561,197566591,277205023,395133181,536866807] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m116917561,m197566591,m277205023,m395133181,m536866807]) (by decide +kernel))
                            · by_cases m116917561 : 116917561∈X
                              · by_cases m197566591 : 197566591∈X
                                · exact forced m131071 m155383 m262147 m524287 m197566591
                                · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  have m395133181 : 395133181∉X := fun hp=>m197566591 (need 395133181 hp 197566591 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                  by_cases m536866807 : 536866807∈X
                                  · have m554410111 : 554410111∉X := fun hp=>(by decide : 554410111≠155383) (clash 554410111 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                                    exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,116916223,197566591,277205023,395133181,554410111] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m116916223,m197566591,m277205023,m395133181,m554410111]) (by decide +kernel))
                                  · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,116916223,197566591,277205023,395133181,536866807] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m116916223,m197566591,m277205023,m395133181,m536866807]) (by decide +kernel))
                              · by_cases m197566591 : 197566591∈X
                                · exact forced m131071 m155383 m262147 m524287 m197566591
                                · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,116916223,116917561,197566591] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m116916223,m116917561,m197566591]) (by decide +kernel))
                          · by_cases m116916223 : 116916223∈X
                            · have m116917561 : 116917561∉X := fun hp=>(by decide : 116917561≠116916223) (clash 116917561 hp 116916223 m116916223 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                              by_cases m197566591 : 197566591∈X
                              · exact forced m131071 m155383 m262147 m524287 m197566591
                              · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,98783263,116917561,197566591] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m98783263,m116917561,m197566591]) (by decide +kernel))
                            · by_cases m116917561 : 116917561∈X
                              · by_cases m197566591 : 197566591∈X
                                · exact forced m131071 m155383 m262147 m524287 m197566591
                                · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,98783263,116916223,197566591] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m98783263,m116916223,m197566591]) (by decide +kernel))
                              · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,98783263,116916223,116917561] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m98783263,m116916223,m116917561]) (by decide +kernel))
                        · by_cases m98783263 : 98783263∈X
                          · by_cases m116916223 : 116916223∈X
                            · have m116917561 : 116917561∉X := fun hp=>(by decide : 116917561≠116916223) (clash 116917561 hp 116916223 m116916223 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                              exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,67108351,116917561] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m67108351,m116917561]) (by decide +kernel))
                            · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,67108351,116916223] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m67108351,m116916223]) (by decide +kernel))
                          · exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,17325313,33554167,67108351,98783263] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m17325313,m33554167,m67108351,m98783263]) (by decide +kernel))
                      · have m17325313 : 17325313∉X := fun hp=>m8662657 (need 17325313 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                        exact False.elim (low [63463,1015423,1048573,4194271,8123383,8662657,12347911,16777183,17325313] (by simp [m63463,m1015423,m1048573,m4194271,m8123383,m8662657,m12347911,m16777183,m17325313]) (by decide +kernel))
                · by_cases m4194271 : 4194271∈X
                  · have m8123383 : 8123383∉X := fun hp=>m1015423 (need 8123383 hp 1015423 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                    have m8662657 : 8662657∉X := fun hp=>(by decide : 8662657≠155383) (clash 8662657 hp 155383 m155383 19423 (Finset.mem_union_left _ (by decide : 19423∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                    by_cases m12347911 : 12347911∈X
                    · by_cases m16777183 : 16777183∈X
                      · have m17325313 : 17325313∉X := fun hp=>m8662657 (need 17325313 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                        by_cases m33554167 : 33554167∈X
                        · have m67108351 : 67108351∉X := fun hp=>(by decide : 67108351≠4194271) (clash 67108351 hp 4194271 m4194271 131071 (Finset.mem_union_right _ m131071) (by decide) (by decide))
                          have m98783263 : 98783263∉X := fun hp=>m3086977 (need 98783263 hp 3086977 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                          by_cases m116916223 : 116916223∈X
                          · have m116917561 : 116917561∉X := fun hp=>(by decide : 116917561≠116916223) (clash 116917561 hp 116916223 m116916223 223 (Finset.mem_union_left _ (by decide : 223∈({223,7933,19423}:Finset ℕ))) (by decide) (by decide))
                            by_cases m197566591 : 197566591∈X
                            · exact forced m131071 m155383 m262147 m524287 m197566591
                            · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                              have m395133181 : 395133181∉X := fun hp=>m197566591 (need 395133181 hp 197566591 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                              have m536866807 : 536866807∉X := fun hp=>m67108351 (need 536866807 hp 67108351 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                              exact False.elim (low [63463,1015423,1048573,3086977,8123383,8662657,17325313,67108351,98783263,116917561,197566591,277205023,395133181,536866807] (by simp [m63463,m1015423,m1048573,m3086977,m8123383,m8662657,m17325313,m67108351,m98783263,m116917561,m197566591,m277205023,m395133181,m536866807]) (by decide +kernel))
                          · by_cases m116917561 : 116917561∈X
                            · by_cases m197566591 : 197566591∈X
                              · exact forced m131071 m155383 m262147 m524287 m197566591
                              · have m277205023 : 277205023∉X := fun hp=>m8662657 (need 277205023 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                have m395133181 : 395133181∉X := fun hp=>m197566591 (need 395133181 hp 197566591 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                have m536866807 : 536866807∉X := fun hp=>m67108351 (need 536866807 hp 67108351 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                                exact False.elim (low [63463,1015423,1048573,3086977,8123383,8662657,17325313,67108351,98783263,116916223,197566591,277205023,395133181,536866807] (by simp [m63463,m1015423,m1048573,m3086977,m8123383,m8662657,m17325313,m67108351,m98783263,m116916223,m197566591,m277205023,m395133181,m536866807]) (by decide +kernel))
                            · by_cases m197566591 : 197566591∈X
                              · exact forced m131071 m155383 m262147 m524287 m197566591
                              · exact False.elim (low [63463,1015423,1048573,3086977,8123383,8662657,17325313,67108351,98783263,116916223,116917561,197566591] (by simp [m63463,m1015423,m1048573,m3086977,m8123383,m8662657,m17325313,m67108351,m98783263,m116916223,m116917561,m197566591]) (by decide +kernel))
                        · have m67108351 : 67108351∉X := fun hp=>(by decide : 67108351≠4194271) (clash 67108351 hp 4194271 m4194271 131071 (Finset.mem_union_right _ m131071) (by decide) (by decide))
                          have m98783263 : 98783263∉X := fun hp=>m3086977 (need 98783263 hp 3086977 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                          exact False.elim (low [63463,1015423,1048573,3086977,8123383,8662657,17325313,33554167,67108351,98783263] (by simp [m63463,m1015423,m1048573,m3086977,m8123383,m8662657,m17325313,m33554167,m67108351,m98783263]) (by decide +kernel))
                      · have m17325313 : 17325313∉X := fun hp=>m8662657 (need 17325313 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                        exact False.elim (low [63463,1015423,1048573,3086977,8123383,8662657,16777183,17325313] (by simp [m63463,m1015423,m1048573,m3086977,m8123383,m8662657,m16777183,m17325313]) (by decide +kernel))
                    · by_cases m16777183 : 16777183∈X
                      · have m17325313 : 17325313∉X := fun hp=>m8662657 (need 17325313 hp 8662657 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                        exact False.elim (low [63463,1015423,1048573,3086977,8123383,8662657,12347911,17325313] (by simp [m63463,m1015423,m1048573,m3086977,m8123383,m8662657,m12347911,m17325313]) (by decide +kernel))
                      · exact False.elim (low [63463,1015423,1048573,3086977,8123383,8662657,12347911,16777183] (by simp [m63463,m1015423,m1048573,m3086977,m8123383,m8662657,m12347911,m16777183]) (by decide +kernel))
                  · have m8123383 : 8123383∉X := fun hp=>m1015423 (need 8123383 hp 1015423 (by decide) (known (by decide +kernel)) (by decide) (by decide))
                    exact False.elim (low [63463,1015423,1048573,3086977,4194271,8123383] (by simp [m63463,m1015423,m1048573,m3086977,m4194271,m8123383]) (by decide +kernel))
          · by_cases m1015423 : 1015423∈X
            · have m1048573 : 1048573∉X := fun hp=>m524287 (need 1048573 hp 524287 (by decide) (known (by decide +kernel)) (by decide) (by decide))
              exact False.elim (low [63463,524287,1048573] (by simp [m63463,m524287,m1048573]) (by decide +kernel))
            · exact False.elim (low [63463,524287,1015423] (by simp [m63463,m524287,m1015423]) (by decide +kernel))
        · exact False.elim (low [63463,262147] (by simp [m63463,m262147]) (by decide +kernel))
      · exact False.elim (low [63463,155383] (by simp [m63463,m155383]) (by decide +kernel))
    · exact False.elim (low [63463,131071] (by simp [m63463,m131071]) (by decide +kernel))
end FermatFixed8039Required
