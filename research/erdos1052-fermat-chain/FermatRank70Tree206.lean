import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets01
import FermatRank60Sets14
import FermatRank62Sets01
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets08
import FermatRank66Sets00
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets04
import FermatRank70Links0401
import FermatRank70Tree205

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6650 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab336 FermatRank64Midwindow.lab396) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6651 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6652 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6646 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab336 FermatRank64Midwindow.lab666) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n6647 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6650 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6638 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab336 FermatRank62Midwindow.lab1711) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6639 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6646 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6656 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab359 FermatRank66Midwindow.lab359) : False:=by
  exact _c.finish FermatRank66Midwindow.lab359 FermatRank66Midwindow.lab359 h 3000000000000001 39 225653985816123606359960540737670757517644763543983003559809360037458230374543709938527451323030539166275098715399944325048968413184 112826992908062438055748854770449787962557710944507824346435994499775913977489457314508432850607466814786772091927327036170429810717 [6930887806957554,7178409948536907,7459199061760108,7780444919975194,8151569979981125,8585168988141666,9098466706192852,9715660810144170,10471847658881250,11419936864741108]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6657 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab234 FermatRank68Midwindow.lab234) : False:=by
  exact _c.finish FermatRank68Midwindow.lab234 FermatRank68Midwindow.lab234 h 3000000000000001 40 112826992908061803179980270368835378758822381771991501779904680018729115187271854969263725661515269583137549357699972162524484206592 56413496454031258104289452283638606561616434689753268536625036994018956348188465555538132330977680838913153814220684046575372444383 [6329451195880887,6514843094443018,6722098547602726,6955327506243164,7219738912814930,7522034351446642,7870983957685248,8278291270574266,8759931587546938,9338296638996841,10045775590811947]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6655 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab234 FermatRank66Midwindow.lab359) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n6656 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6657 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6659 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab357 FermatRank68Midwindow.lab357) : False:=by
  exact _c.finish FermatRank68Midwindow.lab357 FermatRank68Midwindow.lab357 h 3000000000000001 40 184997547312557706636689533678477540700278766327491308672824473415069495979065678875288924150664713633358012211003392 92498773656279449640655695439432998154763403404804314057442137552082400724414055312999091816149251952266089377988067 [6204615991123274,6379345500559101,6574227845193348,6792962956457651,7040215518179242,7321951341347482,7645925026894836,8022404733217402,8465280403713473,8993815039064236,9635520930895567]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6660 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab37 FermatRank66Midwindow.lab37) : False:=by
  exact _c.finish FermatRank66Midwindow.lab37 FermatRank66Midwindow.lab37 h 3000000000000001 41 92498773656278853318344766839238770350139383163745654336412236707534747989532839437644462075332356816679006105501696 46249386828139756856282857459482076995677049169144039344071074662136270856994392278579110774587896793995314309472033 [5742705795430670,5877030509073661,6025189956315399,6189437537667982,6372544127308367,6577955661912798,6810012054169068,7074257203376485,7377887625643979,7730417840268660,8144695392848037,8638500430231686]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6658 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab37 FermatRank68Midwindow.lab357) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n6659 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6660 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6654 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab37 FermatRank66Midwindow.lab359) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6655 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6658 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6663 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab301 FermatRank66Midwindow.lab301) : False:=by
  exact _c.finish FermatRank66Midwindow.lab301 FermatRank66Midwindow.lab301 h 3000000000000001 40 112826992908061803179980270368835378758822381771991501779904680018729115187271854969263725661515269583137549357699972162524484206592 56413496454031278738946428435507361382266163403652097388820877675127180763693291931883947522285152979108016609961321877521536141079 [5983152864426025,6139696919574188,6313580509731084,6507853449835227,6726325334361657,6973817849897824,7256524788452514,7582537504062753,7962631870496014,8411482302228850,8949600108911042]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6664 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab132 FermatRank68Midwindow.lab132) : False:=by
  exact _c.finish FermatRank68Midwindow.lab132 FermatRank68Midwindow.lab132 h 3000000000000001 41 92498773656278853318344766839238770350139383163745654336412236707534747989532839437644462075332356816679006105501696 46249386828139773773160777509482496563221521911359828613026017481461125725924575724758603633011283912647685153655529 [5462830434251715,5577296565266597,5702921522986056,5841420660064149,5994879899718779,6165861517527029,6357548352527839,6573943785129525,6820154374423406,7102797965230931,7430607439232126,7815349034480629]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6662 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab132 FermatRank66Midwindow.lab301) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6663 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6664 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6666 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab170 FermatRank68Midwindow.lab170) : False:=by
  exact _c.finish FermatRank68Midwindow.lab170 FermatRank68Midwindow.lab170 h 3000000000000001 41 881460882094232837343595862256526396553299857593683607655505312646321212400561366947372856730588043618262104357031032519722532864 440730441047119814508746110003640872830403071287124853620618097517819961461530776188327844861918560171505385552615039871528808769 [5321206041009269,5426166460744279,5541068639285442,5667395310244167,5806939482703950,5961890081417579,6134947609754219,6329482876566698,6549758730494208,6801246048611907,7091084286509408,7428770116413284]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6667 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab151 FermatRank60Midwindow.lab151) : False:=by
  exact _c.finish FermatRank60Midwindow.lab151 FermatRank60Midwindow.lab151 h 3000000000000001 42 722646669189678541549568490931552893360463930966762924503220599277615218668225308106597359963534037630304735199232 361323334594842351001506851086040881502091750801779718552899112768175092551321261896392503965737800232186355862719 [4926773714938125,5005178977477675,5090235928089393,5182828529817174,5284004635698657,5395015817103447,5517369400274367,5652897311852955,5803848428463469,5973014356926686,6163903670543764,6380987874387524,6630056088172181]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6665 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab151 FermatRank68Midwindow.lab170) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6666 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6667 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6661 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab151 FermatRank66Midwindow.lab301) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n6662 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6665 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6653 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab151 FermatRank62Midwindow.lab1698) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6654 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6661 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6637 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab151 FermatRank62Midwindow.lab1711) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6638 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6653 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6629 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab151 FermatRank62Midwindow.lab1715) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6630 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6637 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6623 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab151 FermatRank60Midwindow.lab1136) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n6624 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6629 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6672 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab956 FermatRank62Midwindow.lab956) : False:=by
  exact _c.completeState row6672 (by simpa only [same6672] using h) (close6672)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6673 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab399 FermatRank62Midwindow.lab399) : False:=by
  exact _c.completeState row6673 (by simpa only [same6673] using h) (close6673)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6671 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab399 FermatRank62Midwindow.lab956) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6672 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6673 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6675 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab782 FermatRank62Midwindow.lab782) : False:=by
  exact _c.finish FermatRank62Midwindow.lab782 FermatRank62Midwindow.lab782 h 3000000000000001 40 10884201403541962783029035470707709370317249951179336943172705916089261454455440509665868666097908870850462057535435770822672100221779968 5442100701771010011854900800930060129433486273663975917270953282554515247343390846382376127353026132067485629498544588794540067772207941 [7605920305533552,7917611658608009,8274550482488956,8687360590546829,9170274065790243,9742805292700667,10432452298317763,11279244704666081,12343800369734624,13722514762312996,15578525541083398]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6676 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab130 FermatRank62Midwindow.lab130) : False:=by
  exact _c.finish FermatRank62Midwindow.lab130 FermatRank62Midwindow.lab130 h 3000000000000001 41 8923177478247261939342415363995613150560392898751663516628411676467256289976003300673150820262041505663691403423419203584 4461588739123658091176399971790006744640144673866408466026886305522252340010085622687006800949622379843921179191177634491 [6744652887335790,6961902111013761,7205911654569463,7481950449248454,7796767809486411,8159152630705428,8580766778303063,9077423478098764,9671115007448893,10393357543783429,11290972567534301,12436661688550729]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6674 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab130 FermatRank62Midwindow.lab782) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6675 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6676 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6670 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab130 FermatRank62Midwindow.lab956) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6671 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6674 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6680 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab991 FermatRank62Midwindow.lab991) : False:=by
  exact _c.finish FermatRank62Midwindow.lab991 FermatRank62Midwindow.lab991 h 3000000000000001 39 93494578142580057433517702330227155441170683369945697603782764778858196327359020956576955616643325068582044487207133993583855371568358618935853056 46747289071290176873735129292035535410807952995599455689932513525481796140509121281791339781374976463852461709249135849174486015514643827257965669 [12305490565343535,13399231077392035,14784326854745060,16595085271626669,19063350791354205,22626688364322475,28221603734384782,38278261467434903,61673095907585198,177182482357923874]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6681 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab447 FermatRank62Midwindow.lab447) : False:=by
  exact _c.finish FermatRank62Midwindow.lab447 FermatRank62Midwindow.lab447 h 3000000000000001 40 76649510890951482862042419468018188738248823146098068059030760669702797160594453602358475116602084834040306704679855839783291977728 38324755445475894314041922589858701232305126936335730622637232595660370839610684047123559115888757624057641200317965085263064414619 [10027210416638029,10667944526926345,11437244118520459,12378119973909739,13555176162009822,15070105900695372,17092767841731652,19929798361312456,24196987019568607,31340186148360696,45744814607114989]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6679 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab447 FermatRank62Midwindow.lab991) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6680 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6681 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6683 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab866 FermatRank62Midwindow.lab866) : False:=by
  exact _c.finish FermatRank62Midwindow.lab866 FermatRank62Midwindow.lab866 h 3000000000000001 40 174147222456671404528464567531323349925075999218869391090763294657428183271287048154653898657566541933607392920566972333162753603548479488 87073611228336287576305181277736529789179054079042912368358660651923948523405826433057238471245190685840448304641211510761085030300318821 [5950576812625072,6104524403716609,6275420870705175,6466228248728866,6680641472732713,6923330001622090,7200281781356692,7519303957320493,7890770524592345,8328771720695978,8852941785490291]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n6683
