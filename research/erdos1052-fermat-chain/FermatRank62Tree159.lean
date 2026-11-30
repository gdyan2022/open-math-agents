import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash07
import BinaryRank56Sets00
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Sets25
import FermatOrdinaryCountContext
import FermatRank62Tree000
import FermatRank62Tree135
import FermatRank62Tree158

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5099 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set22 FermatRank56Midwindow.set878) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n5100 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5101 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4353 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set22 FermatRank56Midwindow.set879) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:98783263∈X
  · exact n4354 c (admitChoice h (req 98783263 hp) (FermatRank56Midwindow.kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5099 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5102 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set17 FermatRank56Midwindow.set880) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4352 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set17 FermatRank56Midwindow.set881) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:67108351∈X
  · exact n4353 c (admitChoice h (req 67108351 hp) (FermatRank56Midwindow.kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5102 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5103 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set882) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4351 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set883) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact n4352 c (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5103 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n21 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set1025) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12347911∈X
  · exact n22 c (admitChoice h (req 12347911 hp) (FermatRank56Midwindow.kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4351 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n19 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set1026) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4194271∈X
  · exact n20 c (admitChoice h (req 4194271 hp) (FermatRank56Midwindow.kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n21 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5116 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set107 FermatRank56Midwindow.set499) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5118 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set126 FermatRank56Midwindow.set503) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5120 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set143 FermatRank56Midwindow.set415) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5123 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra44 FermatRank56Midwindow.set500) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5126 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra88 FermatNineWindowBoxes.extra178) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5127 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra57 FermatNineWindowBoxes.extra174) : False:=by
  exact c.finish FermatNineWindowBoxes.extra57 FermatNineWindowBoxes.extra174 h 404616347647 36 4209455445149005393817331367808476116222654808127477634861910582434825695123260571648 2104727722635559906068627538647641226379926853145856777198038085831567676814314837051 [1240970543156,1318859769614,1412746390403,1528122922779,1673321223580,1861619531012]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5125 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra57 FermatNineWindowBoxes.extra178) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n5126 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5127 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5128 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra21 FermatNineWindowBoxes.extra201) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5124 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra21 FermatNineWindowBoxes.extra209) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n5125 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5128 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5122 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra21 FermatRank56Midwindow.set500) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n5123 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5124 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5133 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra100 FermatNineWindowBoxes.extra172) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5134 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra89 FermatNineWindowBoxes.extra176) : False:=by
  exact c.finish FermatNineWindowBoxes.extra89 FermatNineWindowBoxes.extra176 h 3236980172827 35 310617207638822710513960587854109036480150733206606027351232649862647064910094995382574625917159117684736 155308603819691993231223294293993260757251667823057498568948417427292562772072717201975258131679615169007 [19369442600745,22696323189480,27751845957965,36356192583227,54266933312138,114363981801229]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5132 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra89 FermatNineWindowBoxes.extra179) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n5133 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5134 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5135 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra61 FermatNineWindowBoxes.extra175) : False:=by
  exact c.finish FermatNineWindowBoxes.extra61 FermatNineWindowBoxes.extra175 h 404616347647 36 9039874670878076649295264017680436403532075111555088441538806868902909430375813221059624173568 4519937335578749190889661655525721278677697646397467067399367299994076400863066985173114352857 [1164674935154,1230728756671,1309356288199,1404525395084,1522069712460,1670931388922,1865549804752]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5131 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra61 FermatNineWindowBoxes.extra179) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n5132 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5135 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5136 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra32 FermatNineWindowBoxes.extra202) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5130 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra32 FermatNineWindowBoxes.extra210) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n5131 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5136 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5137 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set91 FermatNineWindowBoxes.extra208) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5129 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set91 FermatNineWindowBoxes.extra210) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n5130 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5137 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5121 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set91 FermatRank56Midwindow.set500) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n5122 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5129 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5119 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set91 FermatRank56Midwindow.set501) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n5120 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5121 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5117 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set91 FermatRank56Midwindow.set503) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n5118 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5119 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5115 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set91 FermatRank56Midwindow.set505) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n5116 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5117 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5141 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra13 FermatNineWindowBoxes.extra155) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n5141
