import BinarySource8039OrderRule

namespace FermatSource8039Binary
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatSource8039Window (w)
def group0 : List ℕ := [3086977,8662657,17325313,1031068510657,1099494588481,3337294889281,4258896200641,4764716586241,6674589778561,8517792401281]
theorem exclude0 {n y m p : ℕ} (h : Branch n y m) (pr : p.Prime) (mem : p∈group0) : ¬p∣seed n := by
  simp only [group0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denied (t:=2) (k:=7) (d:=24117) (b:=3021441) (v:=2162163) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=2887552) (b:=8597121) (v:=6342751) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=8) (d:=67677) (b:=17259777) (v:=12204466) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=16110445479) (b:=1031068445121) (v:=1031068510656) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=366498196160) (b:=1099494522945) (v:=594768845620) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=3) (k:=1) (d:=1112431629760) (b:=3337294823745) (v:=1380318466744) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=6) (d:=66545253135) (b:=4258896135105) (v:=4258896200640) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=8) (d:=18612174165) (b:=4764716520705) (v:=4764716586240) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=7) (d:=52145232645) (b:=6674589713025) (v:=4378305395575) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact denied (t:=2) (k:=7) (d:=66545253135) (b:=8517792335745) (v:=8517792401280) h pr (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatSource8039Binary
