import EleventhPathBounds

/-! Exact rational budget for the low branch. The finite blocks cover all exceptional values below the elementary geometric bound. -/

namespace FermatEleventhBudgetLow0
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 40000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 40500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 41000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 41500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 42000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 42500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 43000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 43500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 44000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 44500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 45000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 45500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 46000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 46500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 47000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 47500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (40000+500*j.val) := by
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
end FermatEleventhBudgetLow0

namespace FermatEleventhBudgetLow1
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 48000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 48500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 49000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 49500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 50000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 50500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 51000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 51500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 52000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 52500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 53000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 53500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 54000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 54500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 55000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 55500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (48000+500*j.val) := by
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
end FermatEleventhBudgetLow1

namespace FermatEleventhBudgetLow2
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 56000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 56500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 57000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 57500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 58000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 58500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 59000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 59500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 60000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 60500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 61000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 61500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 62000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 62500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 63000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 63500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (56000+500*j.val) := by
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
end FermatEleventhBudgetLow2

namespace FermatEleventhBudgetLow3
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 64000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 64500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 65000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 65500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 66000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 66500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 67000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 67500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 68000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 68500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 69000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 69500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 70000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 70500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 71000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 71500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (64000+500*j.val) := by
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
end FermatEleventhBudgetLow3

namespace FermatEleventhBudgetLow4
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 72000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 72500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 73000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 73500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 74000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 74500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 75000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 75500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 76000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 76500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 77000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 77500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 78000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 78500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 79000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 79500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (72000+500*j.val) := by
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
end FermatEleventhBudgetLow4

namespace FermatEleventhBudgetLow5
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 80000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 80500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 81000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 81500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 82000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 82500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 83000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 83500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 84000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 84500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 85000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 85500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 86000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 86500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 87000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 87500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (80000+500*j.val) := by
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
end FermatEleventhBudgetLow5

namespace FermatEleventhBudgetLow6
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 88000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 88500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 89000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 89500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 90000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 90500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 91000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 91500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 92000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 92500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 93000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 93500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 94000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 94500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 95000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 95500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (88000+500*j.val) := by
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
end FermatEleventhBudgetLow6

namespace FermatEleventhBudgetLow7
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 96000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 96500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 97000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 97500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 98000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 98500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 99000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 99500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 100000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 100500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 101000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 101500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 102000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 102500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 103000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 103500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (96000+500*j.val) := by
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
end FermatEleventhBudgetLow7

namespace FermatEleventhBudgetLow8
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 104000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 104500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 105000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 105500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 106000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 106500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 107000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 107500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 108000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 108500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 109000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 109500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 110000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 110500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 111000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 111500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (104000+500*j.val) := by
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
end FermatEleventhBudgetLow8

namespace FermatEleventhBudgetLow9
open FermatEleventhBudget
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row0 : block 177482 11500 112000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row1 : block 177482 11500 112500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row2 : block 177482 11500 113000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row3 : block 177482 11500 113500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row4 : block 177482 11500 114000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row5 : block 177482 11500 114500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row6 : block 177482 11500 115000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row7 : block 177482 11500 115500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row8 : block 177482 11500 116000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row9 : block 177482 11500 116500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row10 : block 177482 11500 117000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row11 : block 177482 11500 117500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row12 : block 177482 11500 118000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row13 : block 177482 11500 118500 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row14 : block 177482 11500 119000 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem row15 : block 177482 11500 119500 := by decide +kernel
theorem rows (j:Fin 16) : block 177482 11500 (112000+500*j.val) := by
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
end FermatEleventhBudgetLow9

namespace FermatEleventhBudgetLow
open FermatEleventhBudget
private theorem groups (g:Fin 10) (j:Fin 16) : block 177482 11500 (40000+8000*g.val+500*j.val) := by
  fin_cases g
  · exact FermatEleventhBudgetLow0.rows j
  · exact FermatEleventhBudgetLow1.rows j
  · exact FermatEleventhBudgetLow2.rows j
  · exact FermatEleventhBudgetLow3.rows j
  · exact FermatEleventhBudgetLow4.rows j
  · exact FermatEleventhBudgetLow5.rows j
  · exact FermatEleventhBudgetLow6.rows j
  · exact FermatEleventhBudgetLow7.rows j
  · exact FermatEleventhBudgetLow8.rows j
  · exact FermatEleventhBudgetLow9.rows j
theorem estimate {y:ℕ} (yp:y.Prime) (lo:40423≤y) : geometric (height 177482 y)≤target 11500 ∨ narrow (height 177482 y)≤target 11500 := by
  by_cases small : y<120000
  · let edge:=y-40000
    let g:Fin 10:=⟨edge/8000,by dsimp [edge]; omega⟩
    let j:Fin 16:=⟨edge%8000/500,by omega⟩
    let i:Fin 500:=⟨edge%500,Nat.mod_lt _ (by decide)⟩
    have eq : 40000+8000*g.val+500*j.val+i.val=y := by dsimp [g,j,i,edge]; omega
    have got:=groups g j i
    rw [eq] at got
    exact read yp (by omega) got
  · apply Or.inl
    have hh:=shape 177482 y
    apply coarse_sound (by omega)
    change decide (8000000000≤11500*(3*(height 177482 y-2)))=true
    exact decide_eq_true (by omega)
end FermatEleventhBudgetLow
