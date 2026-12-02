import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets03
import FermatRank60Sets08
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets12
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank66Sets02
import FermatRank66Sets04
import FermatRank70Links0359
import FermatRank70Sets02
import FermatRank70Sets04
import FermatRank70Tree174

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5647 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab253 FermatRank60Midwindow.lab703) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5648 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5651 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5657 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab970 FermatRank62Midwindow.lab970) : False:=by
  exact _c.completeState row5657 (by simpa only [same5657] using h) (close5657)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5658 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab422 FermatRank62Midwindow.lab422) : False:=by
  exact _c.completeState row5658 (by simpa only [same5658] using h) (close5658)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5656 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab422 FermatRank62Midwindow.lab970) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5657 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5658 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5660 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab847 FermatRank62Midwindow.lab847) : False:=by
  exact _c.finish FermatRank62Midwindow.lab847 FermatRank62Midwindow.lab847 h 3000000000000001 41 1267087809222513202464794212801813773149304319077559856601607277534117625846462383594581469206361667119253200657600044601442304 633543904611259591804546055799221852369292847676969168355454377462651213056592534933138232179757938592291416003690157704541621 [8685729283671315,9117737510017432,9620792944844671,10213992315560087,10923949888065180,11788900407154863,12865818476138831,14243502930845417,16068403334769527,18600470534345849,22349538448573864,28470563619850035]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5661 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab221 FermatRank62Midwindow.lab221) : False:=by
  exact _c.finish FermatRank62Midwindow.lab221 FermatRank62Midwindow.lab221 h 3000000000000001 42 1038794577849011628346333206165071245115296088479420113916091117596632834753953304685786229123133409962022141952 519397288924508691745813061130788678583152431002601009902973444447626724158742292060022818293338105601079812171 [7580933243051453,7874194708941279,8207572252668007,8589901596309812,9032818864649102,9551965510850318,10168873949767548,10914029183077722,11832061326551160,12991026395433072,14500097858339673,16546143803726989,19477800289268102]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5659 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab221 FermatRank62Midwindow.lab847) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5660 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5661 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5655 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab221 FermatRank62Midwindow.lab970) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5656 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5659 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5666 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab743 FermatRank64Midwindow.lab743) : False:=by
  exact _c.finish FermatRank64Midwindow.lab743 FermatRank64Midwindow.lab743 h 3000000000000001 39 340131293860686336969657358459615917822414060974354279474147059877789420451732515927058395815559652214076939297982367838208503131930624 170065646930343707266789048658095661569349943882226380156347924852582311140938991858435625076990005958804324276355035503507511447485087 [12310286383262788,13405067214431599,14791624385034369,16604535970724920,19076179495818952,22645295532207523,28251434779124561,38334879729768694,61824961053778193,178484027058910066]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5667 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab221 FermatRank66Midwindow.lab221) : False:=by
  exact _c.finish FermatRank66Midwindow.lab221 FermatRank66Midwindow.lab221 h 3000000000000001 40 170065646930343168484828679229807958911207030487177139737073529938894710225866257963529197907779826107038469648991183919104251565965312 85032823465171912533801507107640971928568995016499268038905237380764341637755615428201363958019579787892011482941385795136353111481013 [10360652370302795,11056216162646045,11896957017097309,12933622645496775,14243732494208509,15951913953907215,18272096521606577,21604954626695740,26798558411055565,36014653380086932,56879864675161402]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5665 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab221 FermatRank64Midwindow.lab743) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5666 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5667 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5669 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab344 FermatRank66Midwindow.lab344) : False:=by
  exact _c.finish FermatRank66Midwindow.lab344 FermatRank66Midwindow.lab344 h 3000000000000001 40 278849296195226935604450480124862910955012278085989484894637864889601759061750103146035963133188797051990356356981850112 139424648097614023815267437369919568716648094231230159066672863741254572504343140731064872929772195321447898256872195937 [10030314939852624,10671548684720620,11441495996691257,12383234993284965,13561480942755624,15078121863878469,17103384204091738,19944670589409874,24219598992991589,31379355294048819,45831100760807890]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5670 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab193 FermatRank64Midwindow.lab193) : False:=by
  exact _c.finish FermatRank64Midwindow.lab193 FermatRank64Midwindow.lab193 h 3000000000000001 41 139424648097613467802225240062431455477506139042994742447318932444800879530875051573017981566594398525995178178490925056 69712324048807060195860439415525649973519095766565884399578950663299439174080696727450291018357037012381507754052025163 [8759581038623420,9201206842476585,9716181646845502,10324434054856871,11053830954686958,11944567305675782,13056831164220702,14484999762508163,16385933526787203,19040941642566697,23009735443152855,29588060610940526]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5668 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab193 FermatRank66Midwindow.lab344) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5669 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5670 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5664 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab193 FermatRank64Midwindow.lab743) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5665 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5668 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5673 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab645 FermatRank64Midwindow.lab645) : False:=by
  exact _c.finish FermatRank64Midwindow.lab645 FermatRank64Midwindow.lab645 h 3000000000000001 40 10884201403541962783029035470707709370317249951179336943172705916089261454455440509665868666097908870850462057535435770822672100221779968 5442100701771004392536914692568044865092357655951091410729484596925641488290046581885621741904420525980789419909153757834395775448319309 [9464102260934166,10017559789881298,10674665990077630,11467545072584340,12443125900413934,13672781072577196,15270624527734416,17431139334436335,20515051484743252,25275234674042384,33588468113774869]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5674 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab296 FermatRank64Midwindow.lab296) : False:=by
  exact _c.finish FermatRank64Midwindow.lab296 FermatRank64Midwindow.lab296 h 3000000000000001 41 8923177478247261939342415363995613150560392898751663516628411676467256289976003300673150820262041505663691403423419203584 4461588739123653484299897260754886201249917208954155933732223238670759667587014939106307597248455130903432139965555630259 [8124723744111290,8487177407274143,8904803354119826,9391236741955176,9965009105265924,10651962986664769,11489251842300513,12532288651335741,13867534530386322,15637786449310118,18096989561748521,21744507343934558]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5672 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab296 FermatRank64Midwindow.lab645) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5673 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5674 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5677 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab664 FermatRank64Midwindow.lab664) : False:=by
  exact _c.finish FermatRank64Midwindow.lab664 FermatRank64Midwindow.lab664 h 3000000000000001 40 170065646930343168484828679229807958911207030487177139737073529938894710225866257963529197907779826107038469648991183919104251565965312 85032823465171943636698051505681438748949667107105388727321102572722258888787898795254527282582106761303523082810836910553457535818269 [9464015129783054,10017459666955638,10674549309427910,11467406775653302,12442958549055579,13672573238064839,15270357654091670,17430781067049975,20514539728672604,25274432823339822,33587004862832619]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5678 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab310 FermatRank64Midwindow.lab310) : False:=by
  exact _c.finish FermatRank64Midwindow.lab310 FermatRank64Midwindow.lab310 h 3000000000000001 41 139424648097613467802225240062431455477506139042994742447318932444800879530875051573017981566594398525995178178490925056 69712324048807085694898509669423006573425533379663827308638410382848163141611258930255782574566052366865285839708597219 [8124661095911860,8487107335747990,8904724239126840,9391146431839764,9964904674679406,10651840347159692,11489105088789777,12532108907408916,13867307775808565,15637489097276879,18096578488035643,21743894084505277]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5676 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab310 FermatRank64Midwindow.lab664) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5677 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5678 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5680 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab390 FermatRank64Midwindow.lab390) : False:=by
  exact _c.finish FermatRank64Midwindow.lab390 FermatRank64Midwindow.lab390 h 3000000000000001 41 1328637866643306003787724056482874678993804925681071404195886952647614923639580140340071858654529891461238044132743624368001965359104 664318933321656486989183380193962923565289384119307999690373338200864951346311362704441146852099479725560235722415014702355842866859 [7815303099262718,8142022309784130,8516304602636022,8949351523695392,9456181694625674,10057408122553539,10782110546854906,11672680020349238,12793419779031532,14246804543677895,16206740484779215,18993941041674706]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5681 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab306 FermatRank62Midwindow.lab306) : False:=by
  exact _c.finish FermatRank62Midwindow.lab306 FermatRank62Midwindow.lab306 h 3000000000000001 42 1089255063262605217204884687987745745918016711273396425369679159725006871334961340414202980989018738484337329519460352 544627531631305912283702194348885790655540570847402297906749908192529257952335542588171875978897779028879882853780309 [6923899289712644,7152061644231176,7408395949801580,7698463250779639,8029391321390900,8410468221216296,8854027814943291,9376809769274375,10002119717594033,10763398558772885,11710404126687164,12920545798069469,14521191901408066]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5679 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab306 FermatRank64Midwindow.lab390) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5680 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5681 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5675 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab306 FermatRank64Midwindow.lab664) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n5676 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5679 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5671 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab306 FermatRank64Midwindow.lab675) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n5672 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5675 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5663 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab306 FermatRank62Midwindow.lab1735) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n5664 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5671 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5685 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab732 FermatRank64Midwindow.lab732) : False:=by
  exact _c.finish FermatRank64Midwindow.lab732 FermatRank64Midwindow.lab732 h 3000000000000001 40 633543904611256601232397106400906886574652159538779928300803638767058812923231191797290734603180833559626600328800022300721152 316771952305630429577998079352030110868781064119637538547556707075077997728249342662941947666278142204593706615630627562945183 [5951670008849105,6105704406977068,6276700696579189,6467623827208245,6682172537471700,6925021331453446,7202164970083079,7521419996703584,7893173676914580,8331535507376670,8856168588355929]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5686 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab212 lab212) : False:=by
  exact _c.finish lab212 lab212 h 3000000000000001 41 316771952305628300616198553200453443287326079769389964150401819383529406461615595898645367301590416779813300164400011150360576 158385976152815324499556393878141017931300965731850645506578498166997133967057321596106963362234684811154373051201582269569717 [5530465226010264,5649599518701584,5780505716691301,5925019313828190,6085378314752534,6264339969360899,6465340634589700,6692718572076865,6952030618318391,7250512356130075,7597763852180070,8006801432138630]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5684 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab212 FermatRank64Midwindow.lab732) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5685 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5686 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5688 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab335 lab335) : False:=by
  exact _c.finish lab335 lab335 h 3000000000000001 41 519397288924505814173166603082535622557648044239710056958045558798316417376976652342893114561566704981011070976 259698644462254865378265596326571359709438007135441403191327598568252673380705618962913824117995067971974612833 [5437210666429026,5549930242980092,5673581849336029,5809836888392241,5960725781938930,6128739837948276,6316969888866526,6529298177597119,6770668982664083,7047478444938272,7368149704149264,7744004959397279]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5689 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab181 FermatRank64Midwindow.lab181) : False:=by
  exact _c.finish FermatRank64Midwindow.lab181 FermatRank64Midwindow.lab181 h 3000000000000001 42 259698644462252907086583301541267811278824022119855028479022779399158208688488326171446557280783352490505535488 129849322231127522632964064497076958503850183700932300366464382933802997110798810553206947351832875574326197067 [5101229274242621,5189889003546041,5286360187236139,5391722753424557,5507265312701162,5634538123421401,5775423051268184,5932227244014848,6107810462035022,6305761070374443,6530643864669267,6788356434526793,7086653888502024]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n5689
