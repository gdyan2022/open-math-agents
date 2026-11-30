import BinarySource8039OrderRule

namespace FermatSource8039Binary
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatSource8039Window (w)
def group5 : List ℕ := [341689770906738433,392259217541113921,410853644262694273,424269669930864577,576451818797662273,576471766892619841,614741143466884417,705711805952976961,763307262506103361,763307419171560001]
theorem exclude5 {n y m p : ℕ} (h : Branch n y m) (pr : p.Prime) (mem : p∈group5) : ¬p∣seed n := by
  simp only [group5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denied (t:=2) (k:=8) (d:=1334725667604447) (b:=341689770906672897) (v:=341689770906738432) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=130753072513704640) (b:=392259217541048385) (v:=164227957300995182) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=7) (d:=3209794095802299) (b:=410853644262628737) (v:=410853644262694272) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=141423223310288192) (b:=424269669930799041) (v:=180500870321779767) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=192150606265887424) (b:=576451818797596737) (v:=217002263441559392) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=9007371357697185) (b:=576471766892554305) (v:=576471766892619840) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=9605330366670069) (b:=614741143466818881) (v:=614741143466884416) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=11026746968015265) (b:=705711805952911425) (v:=705711805952976960) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=254435754168701120) (b:=763307262506037825) (v:=511949385176520989) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=11926678424555625) (b:=763307419171494465) (v:=763307419171560000) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatSource8039Binary
