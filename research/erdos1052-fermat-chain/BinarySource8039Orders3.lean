import BinarySource8039OrderRule

namespace FermatSource8039Binary
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatSource8039Window (w)
def group3 : List ℕ := [21355772306849857,31435205810616961,36028238675116033,37205548948193281,62870411621233921,64819525618499137,72057246112428097,72057452270452801,74411096788090177,76842629766081601]
theorem exclude3 {n y m p : ℕ} (h : Branch n y m) (pr : p.Prime) (mem : p∈group3) : ¬p∣seed n := by
  simp only [group3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denied (t:=3) (k:=3) (d:=790954529883328) (b:=21355772306784321) (v:=4157361111725768) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=11) (k:=1) (d:=2857745982783360) (b:=31435205810551425) (v:=13102497354336548) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=16) (d:=549747294237) (b:=36028238675050497) (v:=35417253230925852) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=16) (d:=567711623355) (b:=37205548948127745) (v:=27489867918767737) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=8) (d:=245587545395445) (b:=62870411621168385) (v:=62870411621233920) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=1012805087789049) (b:=64819525618433601) (v:=64819525618499136) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=13) (k:=1) (d:=5542865085571392) (b:=72057246112362561) (v:=63495402806714086) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=1125897691725825) (b:=72057452270387265) (v:=72057452270452800) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=1162673387313909) (b:=74411096788024641) (v:=74411096788090176) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=1200666090095025) (b:=76842629766016065) (v:=76842629766081600) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatSource8039Binary
