import BinarySource8039OrderRule

namespace FermatSource8039Binary
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatSource8039Window (w)
def group1 : List ℕ := [53482845835777,145334175317761,180458891050561,200613594530497,491178833176897,506398709578561,511224774191041,982357989591361,1657295646400321,1899479083894081]
theorem exclude1 {n y m p : ℕ} (h : Branch n y m) (pr : p.Prime) (mem : p∈group1) : ¬p∣seed n := by
  simp only [group1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denied (t:=2) (k:=9) (d:=104458683273) (b:=53482845770241) (v:=12564575260736) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=8) (d:=567711622335) (b:=145334175252225) (v:=122344438474342) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=60152963683520) (b:=180458890985025) (v:=50454917383583) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=66871198176832) (b:=200613594464961) (v:=42559914739317) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=2) (d:=54575425908544) (b:=491178833111361) (v:=26063138625762) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=168799569859520) (b:=506398709513025) (v:=363437459150576) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=5) (k:=1) (d:=102244954838208) (b:=511224774125505) (v:=329845654748215) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=327452663197120) (b:=982357989525825) (v:=816071158862892) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=25895244475005) (b:=1657295646334785) (v:=1657295646400320) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=633159694631360) (b:=1899479083828545) (v:=1778076657612457) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatSource8039Binary
