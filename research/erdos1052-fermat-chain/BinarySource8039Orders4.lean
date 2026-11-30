import BinarySource8039OrderRule

namespace FermatSource8039Binary
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatSource8039Window (w)
def group4 : List ℕ := [80484671290283137,125741781105663937,170848632877980097,170848849210276801,170851728626975041,212133766426876417,212133835813135297,251483626251708481,259276135440678721,270291909336573121]
theorem exclude4 {n y m p : ℕ} (h : Branch n y m) (pr : p.Prime) (mem : p∈group4) : ¬p∣seed n := by
  simp only [group4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denied (t:=2) (k:=7) (d:=628786494455337) (b:=80484671290217601) (v:=23813281449210527) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=41913927035221312) (b:=125741781105598401) (v:=82889264429491793) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=2669509888718439) (b:=170848632877914561) (v:=170848632877980096) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=5) (k:=2) (d:=6833953968411072) (b:=170848849210211265) (v:=10162106401588676) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=2669558259796485) (b:=170851728626909505) (v:=170851728626975040) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=9) (d:=414323762552493) (b:=212133766426810881) (v:=149479552349593321) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=3314591184580239) (b:=212133835813069761) (v:=212133835813135296) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=2) (d:=27942625139078720) (b:=251483626251642945) (v:=218724112602042925) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=5) (k:=1) (d:=51855227088135744) (b:=259276135440613185) (v:=33285214333301683) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=4223311083383955) (b:=270291909336507585) (v:=270291909336573120) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatSource8039Binary
