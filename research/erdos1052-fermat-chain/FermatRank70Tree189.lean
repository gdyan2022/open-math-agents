import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets01
import FermatRank60Sets14
import FermatRank62Sets02
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank66Sets00
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Sets00
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Tree188

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6102 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab430 FermatRank62Midwindow.lab977) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6103 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6104 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6106 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab854 FermatRank62Midwindow.lab854) : False:=by
  exact _c.finish FermatRank62Midwindow.lab854 FermatRank62Midwindow.lab854 h 3000000000000001 41 451314858045388573913962828318015394147762599743103457772803528710171510133559299262734178996504286051640965103490177955039497158656 225657429022696133626597396768658421472060313183874877519610403301053076152626679688067815767146181699224790700374359426084052547813 [5010075711354352,5095427334047177,5188348768474800,5289893790955500,5401321287157459,5524147708318449,5660216493954656,5811791228115979,5981682567226083,6173424141634457,6391520991262807,6641808005375798]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6107 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab229) : False:=by
  exact _c.finish FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab229 h 3000000000000001 42 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151110894439257031488462839834227832274806409094768519429487032968888346591527251057649591471413926713031963 [4664936768096473,4728948147323303,4798078386803094,4872967077240609,4954364994105457,5043159355401786,5140406292504532,5247373057372325,5365593551333877,5496942353179693,5643734859436392,5808864953759092,5995997707347860]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6105 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab854) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6106 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6107 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6101 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab977) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6102 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6105 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6111 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab223 FermatRank66Midwindow.lab378) : False:=by
  exact _c.finish lab223 FermatRank66Midwindow.lab378 h 1443671237959933 40 60574454859494575267892158293298087671537192420892729771209629813861990580455305700316256572856125216113341007917736555441087458897263853568 30287227429747509454063058708360716835644362461354454363669953655423397653926393463650971634566635448135085135765584844899263454342171004389 [5461583528519759,5881284244767560,6398893984751742,7053197408230531,7906580580848297,9066204688470147,10732959003622765,13332612233910548,17952763559276059,28446189318666702,75548021822130276]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6112 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab61 lab346) : False:=by
  exact _c.finish FermatRank66Midwindow.lab61 lab346 h 1443671237959933 41 49660658721681794743700365183739423067644598308064452184026716218177165549486192215858422669566416229946917053532280018960384 24830329360841099582892241046720543281175130978240233941105810737861140295671884750778184439559739810343293796848481190029339 [5034559406010037,5368383039671203,5770635295003295,6264759082024704,6886286204275098,7691783026825939,8777119659803866,10318782811491570,12681168818882647,16757389561436500,25474005003718476,57224787454434497]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6110 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab61 FermatRank66Midwindow.lab378) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6111 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6112 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6115 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab291 FermatRank68Midwindow.lab291) : False:=by
  exact _c.finish FermatRank68Midwindow.lab291 FermatRank68Midwindow.lab291 h 3000000000000001 40 3876765111007652817145098130771077610978380314937134705357416308087167397149139564820240420662792013831253824506735139548229597369424886628352 1938382555503841313996843793880444053327245118902574682240687060447849946026043982166286107015076059910281114713733074345480090109934168308477 [5201817854160318,5301588209502961,5410829448648939,5530957329819658,5663684589311361,5811103121029311,5975795043554480,6160985238880466,6370754627829403,6610344401851856,6886599929672828]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6116 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab120 FermatRank68Midwindow.lab120) : False:=by
  exact _c.finish FermatRank68Midwindow.lab120 FermatRank68Midwindow.lab120 h 3000000000000001 41 3178282158187634863596823371759323076329254291716124939777709837963338595167116301814939050852250638716602691426065921213464576 1589141079093830954511636128011000799830051863472196903860611672362185181283924251492134778359228863861973297446756415432493827 [4818173924229985,4892299350129422,4972725723244527,5060292112877908,5155993488723555,5261018692851712,5376800078423541,5505079222820877,5647995134560065,5808204480442797,5989048267301108,6194787360940184]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6114 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab120 FermatRank68Midwindow.lab291) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6115 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6116 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6119 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab317 FermatRank68Midwindow.lab317) : False:=by
  exact _c.finish FermatRank68Midwindow.lab317 FermatRank68Midwindow.lab317 h 3000000000000001 40 60574454859494575267892158293298087671537192420892729771209629813861990580455305700316256572856125216113341007917736555441087458897263853568 30287227429747520532379207412136506915945590310710052335598682329443852606172138853303869138953414499422296477609053812926424600444726897357 [5201791531687508,5301560166554615,5410799469432335,5530925158049409,5663649917897474,5811065578380814,5975754175111411,6160940481791239,6370705275573758,6610289553766786,6886538417202794]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6120 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab139 FermatRank68Midwindow.lab139) : False:=by
  exact _c.finish FermatRank68Midwindow.lab139 FermatRank68Midwindow.lab139 h 3000000000000001 41 49660658721681794743700365183739423067644598308064452184026716218177165549486192215858422669566416229946917053532280018960384 24830329360841108665210501240557524383826596014488474346177370654049231271514313906733051847335222598546599136594556946086707 [4818151892038574,4892276066934167,4972701051444132,5060265892199649,5155965531165570,5260988776177491,5376767937694034,5505044539227498,5647957520484865,5808163459150090,5989003244836998,6194737586468875]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6118 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab139 FermatRank68Midwindow.lab317) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6119 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6120 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6122 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab199 FermatRank68Midwindow.lab199) : False:=by
  exact _c.finish FermatRank68Midwindow.lab199 FermatRank68Midwindow.lab199 h 3000000000000001 41 473237928589801369280407486666391309933884315788224451337575232920796801409807075783720754475438478250885476624357316839383495772634873856 236618964294902745411597116465616738946158674552787999614034484541706674596751422921064879729274899127726614766984516710041192412270773627 [4707643733452407,4775602294550320,4849194090740391,4929149834123148,5016332326699350,5111767720225920,5216686094520779,5332574764405584,5461249230436342,5604948984335621,5766468956944163,5949343101436769]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6123 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab320 FermatRank62Midwindow.lab320) : False:=by
  exact _c.finish FermatRank62Midwindow.lab320 FermatRank62Midwindow.lab320 h 3000000000000001 42 387973896263139021435159102997964242715973424281753532687708720454509105855360876686393927105987626796460289480720937648128 193986948131571359232514717762096254683850211070420051045438518075242759572932703575034746871656849886395551223368275641477 [4407566131345961,4458588556103504,4513449099478966,4572597765898439,4636557769314962,4705941052114750,4781467926420778,4863992174547616,4954533464811766,5054319697031000,5164843017264748,5287934942380473,5425868659022068]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6121 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab320 FermatRank68Midwindow.lab199) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6122 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6123 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6117 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab320 FermatRank68Midwindow.lab317) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n6118 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6121 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6113 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab320 FermatRank66Midwindow.lab313) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n6114 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6117 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6109 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab320 FermatRank62Midwindow.lab1738) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6110 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6113 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6125 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab52 FermatRank68Midwindow.lab386) : False:=by
  exact _c.finish FermatRank68Midwindow.lab52 FermatRank68Midwindow.lab386 h 1219767446077951 42 92500185075554614409246230840197621039384227819860823795249157060267712081756800815199357773301035594096252794437632 46250092537777848165689534705712110977432876903846395737603222644450712162456609628036033660547039199309682740045851 [3590838615141819,3769559064265370,3977418098419507,4222174333094320,4514609144307034,4870157608662211,5311723152938818,5874816142984731,6617612193695486,7642468746550945,9147697487554021,11574421380931043,16142126250533398]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6127 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab77 lab250) : False:=by
  exact _c.finish lab77 lab250 h 1219767446077951 42 5920011844835495322191758773772647746520590580471092722895946051857133573232435252172758897491266278022160178844008448 2960005922417783365185659058069577258985059688323445669191202385819925613438110448233978661239214976897423683483011843 [3481961016475234,3646927611920467,3837846551044107,4061364872453153,4326611464322975,4646474650762351,5039759553541888,5535023672770902,6177840643639917,7045692600387554,8281821466616379,10183781440814968,13487828939375422]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6129 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab105 lab274) : False:=by
  exact _c.finish lab105 lab274 h 1219767446077951 42 92500185075554614409246230840197621039384227819860823795249157060267712081756800815199357773301035594096252794437632 46250092537777865082825585827567727622415079217258562090591602253659151850566182113500381067805206111458858350803763 [3481949783993774,3646914989358278,3837832222825706,4061348415241963,4326592295790476,4646451945742241,5039732100317494,5534989612598547,6177796964909319,7045634066357345,8281738064711669,10183651265245032,13487592981846634]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6130 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 lab129) : False:=by
  exact _c.finish FermatRank60Midwindow.lab89 lab129 h 1219767446077951 43 722657695902770425072236178439043914370189279842662685900384039533341500638725006368744982603914340578876974956544 361328847951389939363884483948077824840859026443036398982236214832902873059062428855246714387834389381998024770693 [3287012184444439,3425227108314945,3583248221843044,3765661444561827,3978586866479739,4230378851586133,4532748028526368,4902634887747083,5365496216346314,5961425993879880,6757441635699307,7874642401018102,9556550802929387,12376136622235264]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6128 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 lab274) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n6129 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6130 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6126 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 FermatRank68Midwindow.lab321) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n6127 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6128 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6124 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 FermatRank62Midwindow.lab1721) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6125 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6126 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6108 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 FermatRank62Midwindow.lab1738) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6109 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6124 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6100 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 FermatRank62Midwindow.lab1747) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6101 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6108 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6092 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab89 FermatRank60Midwindow.lab1157) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n6093 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6100 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6133 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab185 FermatRank62Midwindow.lab814) : False:=by
  exact _c.finish FermatRank62Midwindow.lab185 FermatRank62Midwindow.lab814 h 1219767446077951 42 88215050769381155404325705375859852828392246074543784899949223575847351152188111128997190259266887277694943232 44107525384691123200073111172136716887389985894597757439464444148538337603959855398570265888557056074243943493 [3396009464599437,3550512621269041,3728630326653414,3936224490381268,4181272200058246,4474914352733080,4833196801190251,5280103563780725,5853158584350333,6614550620178046,7675383754458419,9255543105445221,11859977143433195]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6135 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab364 FermatRank62Midwindow.lab921) : False:=by
  exact _c.finish FermatRank62Midwindow.lab364 FermatRank62Midwindow.lab921 h 1219767446077951 42 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151111752565820273131026844743315635084769953514005908154346357266802151635179174187112998821093216637382213 [3078761277217364,3197623651483192,3332724182883992,3487634343789407,3667055829652151,3877306054831283,4127077427221950,4428669206106861,4800074828263166,5268708520144868,5878499389175986,6704532574933634,7886623393797005]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n6135
