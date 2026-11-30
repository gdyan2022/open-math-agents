import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets10
import BinaryChildSieveSets13
import BinaryChildSieveSets14
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import FermatOrdinaryCountContext
import FermatRank60Clash01
import FermatRank60Sets00
import FermatRank60Sets07
import FermatRank60Sets09
import FermatRank62Sets00
import FermatRank62Sets06
import FermatRank62Sets09
import FermatRank62Sets13
import FermatRank62Tree149

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4835 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s336 FermatWindowSuccessorSieve.s677) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4838 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab26 FermatWindowSuccessorSieve.s696) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4841 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab502 lab1056) : False:=by
  exact c.finish lab502 lab1056 h 1750016138891931 32 5014292055494351389937678378240720656689504729197254908165565674864315829337801964694147765895168 2507146027747177127610500045255250571801235900874025627957036545474386143292749309044618499627447 [56000516444541806,176992887529551944868686252712640]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4842 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab34 lab724) : False:=by
  exact c.finish lab34 lab724 h 1219767446077951 33 39174156683549620233888112330005630130386755696853553970043481834877467416701577849173029421056 19587078341774853425543429481087311964385790260083273060220927705258981512462280768335678212041 [14924832357354487,23000870254753230,54250500305617140]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4840 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab34 lab1056) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n4841 c (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4842 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4843 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s431 lab1082) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s431 lab1082 h 272575268329471 34 1224192396360925632309003510312675941574586115526673561563858807339920856771924307786657169408 612096198180471507032107285306008935791701193037044584279878535541248929729288987884679630767 [2394610956768448,3133951598824585,4663957668410779,9710519037005212]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4839 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s431 lab1084) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:83420448834847∈X
  · exact n4840 c (admitChoice h (req 83420448834847 hp) (FermatWindowSuccessorSieve.kill83420448834847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4843 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4837 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s431 FermatWindowSuccessorSieve.s696) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n4838 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4839 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4847 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab504 lab1057) : False:=by
  exact c.finish lab504 lab1057 h 1749019855281960 32 2692068625948125651290895383550051202477752905215184854355531183174309204027896032134433686597399553769472 1346034312974063595238948251017315768779057755364426525766976728448988438194345438152200949898691888490641 [55968635369022746,574517244441891261794301426014289]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4848 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab36 lab727) : False:=by
  exact c.finish lab36 lab727 h 1219767446077951 33 21031786140219731650710120183984775019357444571993631674652587368549290656467937751050263176542184013824 10515893070109889080259972490148951218806792534641195845047811920099697935835757414481210282605920791023 [14922635573909105,22995490243862285,54219615513708088]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4846 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab36 lab1057) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n4847 c (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4848 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4849 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab24 lab1083) : False:=by
  exact c.finish FermatRank60Midwindow.lab24 lab1083 h 272575268329471 34 657243316881866614084691255749524219354920142874800989832893355267165333014623054720320724266943250432 328621658440937973099892625981201545055378300610915619890148890732377937534936724881521410933312848601 [2394556062468645,3133854725680022,4663736417630458,9709529059997396]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4845 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab24 FermatWindowSuccessorSieve.s694) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:83420448834847∈X
  · exact n4846 c (admitChoice h (req 83420448834847 hp) (FermatWindowSuccessorSieve.kill83420448834847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4849 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4851 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab32 lab1054) : False:=by
  exact c.finish lab32 lab1054 h 609883723038847 34 298875096767804109450440310134930649798482938361004287491176466635722865422833082955726848 149437548383904508795138225407544967091494544864087841405105187214622778675463977951155729 [2070387892227576,2232386469319262,2434806187666642,2694932028219386]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4852 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s256 lab1080) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s256 lab1080 h 272575268329471 35 9339846773993878420326259691716582806202591823781383984099264582366339544463533842366464 4669923386997071880407419474758967107555216631958729473750267150789464833438234940669223 [1231981741045716,1374248175757689,1566052602745965,1838723526383326,2257062486216707]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4850 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s256 FermatRank60Midwindow.lab748) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:83420448834847∈X
  · exact n4851 c (admitChoice h (req 83420448834847 hp) (FermatWindowSuccessorSieve.kill83420448834847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4852 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4844 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s256 FermatWindowSuccessorSieve.s694) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n4845 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4850 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4836 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s256 FermatWindowSuccessorSieve.s696) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n4837 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4844 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4834 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s256 FermatWindowSuccessorSieve.s699) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n4835 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4836 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4832 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s256 FermatWindowSuccessorSieve.s702) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n4833 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4834 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4830 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s256 FermatWindowSuccessorSieve.s705) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4831 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4832 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4855 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s311 FermatWindowSuccessorSieve.s557) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4857 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab5 FermatWindowSuccessorSieve.s552) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4858 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s281 FermatRank60Midwindow.lab587) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4856 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s281 FermatWindowSuccessorSieve.s552) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10427556104353∈X
  · exact n4857 c (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4858 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4854 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s281 FermatWindowSuccessorSieve.s557) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n4855 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4856 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4861 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s339 FermatWindowSuccessorSieve.s554) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4862 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s304 FermatWindowSuccessorSieve.s560) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4860 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s304 FermatWindowSuccessorSieve.s562) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n4861 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4862 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4863 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s214 FermatWindowSuccessorSieve.s579) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4859 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s214 FermatWindowSuccessorSieve.s583) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n4860 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4863 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4853 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s214 FermatWindowSuccessorSieve.s587) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4854 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4859 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n4853
