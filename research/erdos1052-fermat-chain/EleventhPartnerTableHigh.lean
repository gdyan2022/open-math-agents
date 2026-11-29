import EleventhPathBounds

/-! Exact rational budget for the high branch. The finite blocks cover all exceptional values below the elementary geometric bound. -/

namespace FermatEleventhBudgetHigh0
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 25000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 25500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 26000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 26500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 27000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 27500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 28000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 28500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 29000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 29500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 30000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 30500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 31000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 31500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 32000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 32500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (25000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh0

namespace FermatEleventhBudgetHigh1
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 33000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 33500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 34000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 34500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 35000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 35500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 36000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 36500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 37000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 37500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 38000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 38500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 39000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 39500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 40000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 40500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (33000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh1

namespace FermatEleventhBudgetHigh2
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 41000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 41500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 42000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 42500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 43000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 43500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 44000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 44500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 45000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 45500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 46000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 46500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 47000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 47500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 48000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 48500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (41000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh2

namespace FermatEleventhBudgetHigh3
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 49000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 49500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 50000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 50500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 51000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 51500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 52000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 52500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 53000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 53500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 54000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 54500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 55000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 55500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 56000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 56500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (49000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh3

namespace FermatEleventhBudgetHigh4
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 57000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 57500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 58000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 58500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 59000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 59500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 60000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 60500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 61000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 61500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 62000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 62500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 63000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 63500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 64000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 64500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (57000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh4

namespace FermatEleventhBudgetHigh5
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 65000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 65500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 66000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 66500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 67000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 67500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 68000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 68500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 69000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 69500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 70000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 70500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 71000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 71500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 72000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 72500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (65000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh5

namespace FermatEleventhBudgetHigh6
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 73000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 73500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 74000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 74500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 75000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 75500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 76000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 76500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 77000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 77500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 78000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 78500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 79000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 79500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 80000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 80500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (73000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh6

namespace FermatEleventhBudgetHigh7
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 81000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 81500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 82000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 82500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 83000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 83500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 84000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 84500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 85000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 85500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 86000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 86500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 87000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 87500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 88000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 88500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (81000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh7

namespace FermatEleventhBudgetHigh8
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 89000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 89500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 90000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 90500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 91000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 91500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 92000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 92500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 93000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 93500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 94000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 94500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 95000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 95500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 96000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 96500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (89000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh8

namespace FermatEleventhBudgetHigh9
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 97000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 97500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 98000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 98500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 99000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 99500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 100000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 100500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 101000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 101500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 102000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 102500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 103000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 103500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 104000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 104500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (97000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh9

namespace FermatEleventhBudgetHigh10
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 105000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 105500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 106000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 106500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 107000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 107500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 108000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 108500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 109000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 109500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 110000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 110500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 111000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 111500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 112000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 112500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (105000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh10

namespace FermatEleventhBudgetHigh11
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 155384 15500 113000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 155384 15500 113500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 155384 15500 114000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 155384 15500 114500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 155384 15500 115000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 155384 15500 115500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 155384 15500 116000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 155384 15500 116500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 155384 15500 117000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 155384 15500 117500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 155384 15500 118000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 155384 15500 118500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 155384 15500 119000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 155384 15500 119500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 155384 15500 120000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 155384 15500 120500 := by decide +kernel
theorem rows (j:Fin 16) : block 155384 15500 (113000+500*j.val) := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end FermatEleventhBudgetHigh11

namespace FermatEleventhBudgetHigh
open FermatEleventhBudget
private theorem groups (g:Fin 12) (j:Fin 16) : block 155384 15500 (25000+8000*g.val+500*j.val) := by
  fin_cases g
  · exact FermatEleventhBudgetHigh0.rows j
  · exact FermatEleventhBudgetHigh1.rows j
  · exact FermatEleventhBudgetHigh2.rows j
  · exact FermatEleventhBudgetHigh3.rows j
  · exact FermatEleventhBudgetHigh4.rows j
  · exact FermatEleventhBudgetHigh5.rows j
  · exact FermatEleventhBudgetHigh6.rows j
  · exact FermatEleventhBudgetHigh7.rows j
  · exact FermatEleventhBudgetHigh8.rows j
  · exact FermatEleventhBudgetHigh9.rows j
  · exact FermatEleventhBudgetHigh10.rows j
  · exact FermatEleventhBudgetHigh11.rows j
theorem estimate {y:ℕ} (yp:y.Prime) (lo:25000≤y) : geometric (height 155384 y)≤target 15500 ∨ narrow (height 155384 y)≤target 15500 := by
  by_cases small : y<121000
  · let edge:=y-25000
    let g:Fin 12:=⟨edge/8000,by dsimp [edge]; omega⟩
    let j:Fin 16:=⟨edge%8000/500,by omega⟩
    let i:Fin 500:=⟨edge%500,Nat.mod_lt _ (by decide)⟩
    have eq : 25000+8000*g.val+500*j.val+i.val=y := by dsimp [g,j,i,edge]; omega
    have got:=groups g j i
    rw [eq] at got
    exact read yp (by omega) got
  · apply Or.inl
    have hh:=shape 155384 y
    apply coarse_sound (by omega)
    change decide (8000000000≤15500*(3*(height 155384 y-2)))=true
    exact decide_eq_true (by omega)
end FermatEleventhBudgetHigh
