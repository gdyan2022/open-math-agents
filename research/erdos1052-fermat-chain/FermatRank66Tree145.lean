import BinaryChildSieveSets10
import BinaryChildSieveSets12
import BinaryChildSieveSets31
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Sets01
import FermatRank60Sets14
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank62Sets21
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank64Sets11
import FermatRank66Sets00
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Tree142
import FermatRank66Tree144

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4610 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatWindowSuccessorSieve.s1259) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n4611 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4612 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4697 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab939 FermatRank62Midwindow.lab939) : False:=by
  exact _c.finish FermatRank62Midwindow.lab939 FermatRank62Midwindow.lab939 h 3000000000000001 36 15143613714873643816973039573324521917884298105223182442802407453465497645113826425079064143214031304028335251979434138860271864724315963392 7571806857436845894549735527661509896813129704286806400722643139419556892638256863228743180556245131873330118135071240735308982764176736197 [11364309533247659,12347948208654277,13593770379949426,15222719862603080,17443644678046268,20650893850786099,25689058863250960]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4698 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab382 FermatRank62Midwindow.lab382) : False:=by
  exact _c.finish FermatRank62Midwindow.lab382 FermatRank62Midwindow.lab382 h 3000000000000001 37 12415164680420448685925091295934855766911149577016113046006679054544291387371548053964605667391604057486729263383070004740096 6207582340210249096570828141559302831525510715479909040743713002637835376670345207574848739880682221249320879405126728447547 [9278669354649818,9851387943360404,10539076532798171,11380216992253557,12432621717233565,13787314673615643,15596379799003521,18134477150620995]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4696 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab382 FermatRank62Midwindow.lab939) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4697 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4698 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4699 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab103 FermatRank62Midwindow.lab769) : False:=by
  exact _c.finish FermatRank62Midwindow.lab103 FermatRank62Midwindow.lab769 h 1219767446077951 38 23125046268888653602311557710049405259846056954965205948812289265066928020439200203799839443325258898524063198609408 11562523134444413986756624246696639792710410365314901435308546020492036348786616457932349079314937818637872362059323 [5039546379774838,5505515874424873,6100966530059485,6888575924708317,7979258468166170,9589624579725290,12207260492782225,17207286620178708,30558176848061215]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4695 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab103 FermatRank62Midwindow.lab939) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4696 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4699 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4703 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab977 FermatRank62Midwindow.lab977) : False:=by
  exact _c.finish FermatRank62Midwindow.lab977 FermatRank62Midwindow.lab977 h 3000000000000001 36 242297819437978301071568633173192350686148769683570919084838519255447962321821222801265026291424500864453364031670946221764349835589055414272 121148909718989711550775542926523678292952637867823975360809425068097934182081734563830057427153368175316192764520984358845129414386176637157 [7774053845423982,8144354681477348,8576930903498112,9088934538954328,9704453075552148,10458409132240678,11403424770545764]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4704 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab430 FermatRank62Midwindow.lab430) : False:=by
  exact _c.finish FermatRank62Midwindow.lab430 FermatRank62Midwindow.lab430 h 3000000000000001 37 198642634886727178974801460734957692270578393232257808736106864872708662197944768863433690678265664919787668214129120075841536 99321317443364130849863544860210972631216075543836124854320677861064004016823002166525017741185541130905897818022058212916507 [6788222305438523,7034982275574598,7316129443481820,7639390198030502,8014993027198876,8456770584642659,8983900521195511,9623763206378990]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4702 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab430 FermatRank62Midwindow.lab977) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4703 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4704 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4705 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab854) : False:=by
  exact _c.finish FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab854 h 1219767446077951 38 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151110894439257031488462839834227832274806409094768519429487032968888346591527251057649591471413926713031963 [4220657075896809,4521287837075878,4888859479825043,5348531512967166,5939877417408891,6728932477308821,7834751307535756,9495981967523280,12271393004871357]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4701 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab977) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4702 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4705 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4708 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab61 lab378) : False:=by
  exact _c.finish lab61 lab378 h 1219767446077951 37 49660658721681794743700365183739423067644598308064452184026716218177165549486192215858422669566416229946917053532280018960384 24830329360841099582892241046720543281175130978240233941105810737861140295671884750778184439559739810343293796848481190029339 [4543382878594423,4915425175667783,5381258454336347,5981464759658548,6783984353020605,7911843066392891,9613174534590703,12474464789075824]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4709 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab320 lab313) : False:=by
  exact _c.finish FermatRank62Midwindow.lab320 lab313 h 980756872896511 38 387973896263139021435159102997964242715973424281753532687708720454509105855360876686393927105987626796460289480720937648128 193986948131571359232514717762096254683850211070420051045438518075242759572932703575034746871656849886395551223368275641477 [3987797928360631,4348108175524621,4806519426239293,5409410020654133,6237861588924595,7447587364106304,9380465812920774,12961363059886305,21864246684446145]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4707 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab320 FermatRank62Midwindow.lab1738) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n4708 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4709 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4710 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 FermatRank62Midwindow.lab1721) : False:=by
  exact _c.finish FermatRank60Midwindow.lab89 FermatRank62Midwindow.lab1721 h 721835618979967 39 722657695902770425072236178439043914370189279842662685900384039533341500638725006368744982603914340578876974956544 361328847951389939363884483948077824840859026443036398982236214832902873059062428855246714387834389381998024770693 [2981243609147282,3248853985128313,3588374592171617,4033288900421925,4641687455055765,5523960450787315,6918750605684295,9455453581403208,15508270906623316,48893667211463280]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4706 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 FermatRank62Midwindow.lab1738) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4707 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4710 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4700 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 FermatRank62Midwindow.lab1747) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n4701 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4706 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4694 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 FermatRank60Midwindow.lab1157) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n4695 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4700 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4713 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab185 FermatRank62Midwindow.lab814) : False:=by
  exact _c.finish FermatRank62Midwindow.lab185 FermatRank62Midwindow.lab814 h 1219767446077951 38 88215050769381155404325705375859852828392246074543784899949223575847351152188111128997190259266887277694943232 44107525384691123200073111172136716887389985894597757439464444148538337603959855398570265888557056074243943493 [3072579991780443,3204121146023281,3355767293988072,3532509158034471,3741138284262641,3991139828113287,4296174934391334,4676663156491499,5164551692073823]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4715 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab364 FermatRank62Midwindow.lab921) : False:=by
  exact _c.finish FermatRank62Midwindow.lab364 FermatRank62Midwindow.lab921 h 1219767446077951 38 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151111752565820273131026844743315635084769953514005908154346357266802151635179174187112998821093216637382213 [2785545917482377,2885660368411661,2999451764595592,3129928257246904,3281049952846662,3458137832687361,3668513268641734,3922535582551791,4235360142585146]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4716 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab83 FermatRank62Midwindow.lab1190) : False:=by
  exact _c.finish FermatRank62Midwindow.lab83 FermatRank62Midwindow.lab1190 h 828652498124287 39 689180084135790276596294573248905100221814422457373319530853309186307430876469618195290548900522556856991744 344590042067901063375956389690258605692689175415650791605033709202035096856149489776866178258353248494120517 [2268157832459339,2376813489315491,2503211272824456,2652083121760987,2830007887166196,3046409844233940,3315283542226552,3658346446477906,4111218928587196,4736669358148219]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4714 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab83 FermatRank62Midwindow.lab1235) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4715 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4716 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4712 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab83 FermatRank62Midwindow.lab1258) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n4713 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4714 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4719 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab256 FermatRank62Midwindow.lab873) : False:=by
  exact _c.finish FermatRank62Midwindow.lab256 FermatRank62Midwindow.lab873 h 1219767446077951 38 1411440812310098486469211286013757645254275937192700558399187577213557618435009778063955044148270196443119091712 705720406155059003653375602815096978342520617853812742848596487418237700262749328513846177100392396114725221733 [2747564020145282,2843834029959581,2953052335699471,3078019595946309,3222406920797766,3391122534874196,3590880831849361,3831117361874968,4125522756894461]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4720 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab144 FermatRank62Midwindow.lab1726) : False:=by
  exact _c.finish FermatRank62Midwindow.lab144 FermatRank62Midwindow.lab1726 h 721835618979967 39 2756720336543161106385178292995620400887257689829493278123413236745229723505878472781162195602090227427966976 1378360168271605238085704433329074866943254849058233373424320198189640427162800457873845392444005824222247163 [2177690067829486,2299751055462840,2444152660493501,2617646169735937,2830007887166195,3095947115403049,3438666720043486,3897027947435331,4541439931780247,5514024850243093]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4718 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab144 FermatRank62Midwindow.lab1730) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n4719 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4720 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4723 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab97 FermatRank64Midwindow.lab417) : False:=by
  exact _c.finish FermatRank64Midwindow.lab97 FermatRank64Midwindow.lab417 h 1219767446077951 38 5920011844835495322191758773772647746520590580471092722895946051857133573232435252172758897491266278022160178844008448 2960005922417792371471541066783917166426639250117734289718944982147863092834162163109640064793022842678154656374110053 [2515752180277026,2590129866338254,2673564540392888,2767817762505294,2875139588081271,2998450511281261,3141611272847778,3309834369066328,3510332414603549]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4724 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab214 FermatRank64Midwindow.lab587) : False:=by
  exact _c.finish FermatRank62Midwindow.lab214 FermatRank64Midwindow.lab587 h 828652498124287 39 11026881346172644425540713171982481603549030759317973112493652946980918894023513891124648782408360909711867904 5513440673086425080048160235558928882865139294735945421937334392915989441735036751381033550741622794810079077 [2090306955150531,2177554542761008,2277765510852450,2394060902568681,2530651071186442,2693356351853056,2890457947357895,3134152234566005,3443174656662973,3847860432079855]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4722 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab214 FermatRank62Midwindow.lab1276) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4723 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4724 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4726 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab60 FermatRank64Midwindow.lab908) : False:=by
  exact _c.finish FermatRank64Midwindow.lab60 FermatRank64Midwindow.lab908 h 721835618979967 39 11562523134444326801155778855024702629923028477482602974406144632533464010219600101899919721662629449262031599304704 5781261567222274304125723155360984207422672465320857878111779233031148894126969172149139574929376564818655250642683 [2033020633926909,2135080828751165,2254370482758151,2395654743132746,2565634397681135,2774039806499679,3035561260943311,3373470865974428,3826960969430464,4467566354638570]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4727 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatRank64Midwindow.lab913) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s407 FermatRank64Midwindow.lab913 h 721835618979967 40 21536877629243446143634205414028284381931700701792916235339165912072107214889675568602829653141329901780992 10768438814621967903025353656232084263295082163085772891319109134713363077858528515509010852391874740778747 [1759324538983517,1826643008011112,1903303704000291,1991396352938048,2093684153039388,2213898855660438,2357205894655393,2530966039201586,2746040330646020,3019151412646643,3377454584719348]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4725 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatRank62Midwindow.lab1980) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4726 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4727 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n4725
