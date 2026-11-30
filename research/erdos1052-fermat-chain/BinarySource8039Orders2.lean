import BinarySource8039OrderRule

namespace FermatSource8039Binary
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatSource8039Window (w)
def group2 : List ℕ := [3422902528584001,4361208574575361,4503633986322433,4650782324136001,5338909042606081,9007265817264193,10013380852353601,11549347245523201,13669559868325441,15717602905308481]
theorem exclude2 {n y m p : ℕ} (h : Branch n y m) (pr : p.Prime) (mem : p∈group2) : ¬p∣seed n := by
  simp only [group2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denied (t:=2) (k:=6) (d:=53482852009125) (b:=3422902528518465) (v:=3422902528584000) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=1453736191525120) (b:=4361208574509825) (v:=2485757587014628) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=18) (d:=17180000253) (b:=4503633986256897) (v:=975429915193062) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=5) (k:=3) (d:=37206258593088) (b:=4650782324070465) (v:=3421800524219551) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=16) (d:=81465286905) (b:=5338909042540545) (v:=3252891083483462) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=3002421939088064) (b:=9007265817198657) (v:=1980312252479170) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=3337793617451200) (b:=10013380852288065) (v:=8019092121580091) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=8) (d:=45114637677825) (b:=11549347245457665) (v:=10501326626513848) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=5) (k:=1) (d:=2733911973665088) (b:=13669559868259905) (v:=9694096473477748) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=5) (k:=1) (d:=3143520581061696) (b:=15717602905242945) (v:=4128369818420528) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatSource8039Binary
