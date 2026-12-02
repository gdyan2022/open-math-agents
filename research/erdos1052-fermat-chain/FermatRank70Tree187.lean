import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets05
import FermatRank60Sets18
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets03
import FermatRank66Sets05
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank70Links0361
import FermatRank70Tree186

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6044 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab295 FermatRank64Midwindow.lab295) : False:=by
  exact _c.finish FermatRank64Midwindow.lab295 FermatRank64Midwindow.lab295 h 3000000000000001 41 6665442489636576833777440426079704206508490832518389765702776628819306288366953634305461138422526403506239698815682632914138493353984 3332721244818301591200559763531456970300345311182863335806417591750388254387784602681414575723719551085865482376410794459085975575171 [10371818482946475,11050681997960904,11867259175841990,12868184881708292,14123829580225450,15745601710459292,17920968650289984,20991721818638084,25653927064003557,33577489558212869,50025327511073310,104765882210194810]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6042 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab295 FermatRank64Midwindow.lab644) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6043 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6044 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6047 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab663 FermatRank64Midwindow.lab663) : False:=by
  exact _c.completeState row6047 (by simpa only [same6047] using h) (close6047)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6048 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab309 FermatRank64Midwindow.lab309) : False:=by
  exact _c.finish FermatRank64Midwindow.lab309 FermatRank64Midwindow.lab309 h 3000000000000001 41 104147538900571513027772506657495378226695169258099840089105884825301660755733650536022830287851975054784995293995041139283413958656 52073769450285962364535017678127917436522259889392455640625792634665686896753753893697451500652070703952733823961563178873707807411 [10371716388933152,11050563204620148,11867118665044670,12868015321532771,14123619794779501,15745333739812741,17920611603727688,20991217522819351,25653151068459805,33576118653314669,50022186499687577,104751647845908917]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6046 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab309 FermatRank64Midwindow.lab663) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6047 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6048 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6050 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab172 FermatRank64Midwindow.lab841) : False:=by
  exact _c.finish FermatRank66Midwindow.lab172 FermatRank64Midwindow.lab841 h 2887385612654527 41 992467012031673994832962094516969192932383244922011707753941377277768319167824842420406626753817969572105007408976175158485637198437495292821504 496233506015839058180798987296137654611972456053690442062718042888527091067668784026589331184215225842423540383683465904102586822507067444920571 [9872829012774763,10508402695166185,11271208564580516,12203700894890580,13369585619188531,14869020130994932,16869036308106018,19670538691553744,23876032397019391,30893842254736358,44962003563500752,87428639416900970]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6051 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab432 FermatRank66Midwindow.lab417) : False:=by
  exact _c.finish FermatRank60Midwindow.lab432 FermatRank66Midwindow.lab417 h 2887385612654527 42 813652647660714945529472708261682642396056009828905000696139725197669224654169144812678361623843555115507775734336258900651671552 406826323830359495765636816513063834569628788966018452286213857944167854621579198622900951787133917123465077629225595546699663621 [8446217496477494,8862362219005562,9345855557016731,9914486478619901,10592913652295105,11416335970559287,12436798073350335,13734637690189839,15440735878555430,17783683870268713,21201889260165178,26655995251698876,36736283568638133]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6049 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab432 FermatRank64Midwindow.lab841) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6050 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6051 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6045 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab432 FermatRank64Midwindow.lab867) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n6046 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6049 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6041 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab432 FermatRank62Midwindow.lab1884) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n6042 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6045 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6033 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab432 FermatRank60Midwindow.lab1500) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6034 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6041 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6056 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab758 FermatRank64Midwindow.lab758) : False:=by
  exact _c.finish FermatRank64Midwindow.lab758 FermatRank64Midwindow.lab758 h 3000000000000001 39 242301516609295408894766136356681931868257628154788014588364594061955156046832236919044586609818840227564699074457074013302157519149779124224 121150758304648240020751499417487475358334207869251009563780904412357200513114016935686024198409185608082567448053675449855029931009218824751 [8822095818022169,9296897835649483,9856018001618047,10524105568552533,11336454937329744,12345447770890383,13632317589349533,15330186454895265,17673368483839453,21116079818388037]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6057 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab278 FermatRank68Midwindow.lab278) : False:=by
  exact _c.finish FermatRank68Midwindow.lab278 FermatRank68Midwindow.lab278 h 3000000000000001 40 121150758304647704447383068178340965934128814077394007294182297030977578023416118459522293304909420113782349537228537006651078759574889562112 60575379152324161969637359660760905525311573987321220846786727351806306491092430780038018454793693459561503834249420617750937867003517720549 [7822588798167670,8158887601166778,8545605295954171,8994999122729974,9523649790696773,10154552091926439,10920548494645558,11870232891184587,13078680172880043,14668329672196546,16853332310840661]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6055 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab278 FermatRank64Midwindow.lab758) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n6056 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6057 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6059 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab375 FermatRank68Midwindow.lab375) : False:=by
  exact _c.finish FermatRank68Midwindow.lab375 FermatRank68Midwindow.lab375 h 3000000000000001 40 198645665932791734748406422915449863866224611774635009935580987597087213050334263870282803130821180448122015560140688208166912 99322832966396387880143453661118951523482718425528474203756159532478787043639270076771092525660667758643226436459329236686801 [7632791504372010,7947484127865216,8308044828960610,8725290155927753,9213727795237677,9793277921193963,10492056927818042,11351076212418444,12432592087874143,13835909154776147,15729755885966577]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6060 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab275 FermatRank64Midwindow.lab275) : False:=by
  exact _c.finish FermatRank64Midwindow.lab275 FermatRank64Midwindow.lab275 h 3000000000000001 41 99322832966395867374203211457724931933112305887317504967790493798543606525167131935141401565410590224061007780070344104083456 49661416483198228339466254753179542964328690104842193931140685232453694240121106544375130075862926165532304980633178754473499 [6910238369328727,7142995150231768,7405215420076186,7702871638686802,8043667454382696,8437713966631679,8898549860530485,9444728299696388,10102375418415792,10909493304603131,11923573107397850,13235925913302963]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6058 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab275 FermatRank68Midwindow.lab375) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n6059 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6060 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6054 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab275 FermatRank64Midwindow.lab758) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6055 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6058 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6063 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab731 FermatRank64Midwindow.lab731) : False:=by
  exact _c.finish FermatRank64Midwindow.lab731 FermatRank64Midwindow.lab731 h 3000000000000001 40 473245149627530095497590110071644398180190679989820340992899597777256164153969212732508958222302422319462302879798972682230776404589412352 236622574813766379341560830196937322373724709592943561206374455171247165292886401785128354760760071138790559279384275170204174128563767727 [7107956152826381,7366603008857715,7660008410371790,7995683663700778,8383472328094761,8836531597940949,9372854764571670,10017718017047167,10807780023227204,11798302033145411,13076662305959636]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6064 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab233 FermatRank68Midwindow.lab233) : False:=by
  exact _c.finish FermatRank68Midwindow.lab233 FermatRank68Midwindow.lab233 h 3000000000000001 41 236622574813765047748795055035822199090095339994910170496449798888628082076984606366254479111151211159731151439899486341115388202294706176 118311287406883271622463247036101089663393530920401986308450649910432267883625778339591518361298668399607449622428664479861726318956790373 [6487161928014595,6681318936551813,6898371109163128,7142621906387119,7419525406232658,7736098400936881,8101523271521706,8528053294488470,9032413530599720,9638045578031531,10378855420262750,11305786098401903]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6062 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab233 FermatRank64Midwindow.lab731) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n6063 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6064 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6066 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab355 FermatRank68Midwindow.lab355) : False:=by
  exact _c.finish FermatRank68Midwindow.lab355 FermatRank68Midwindow.lab355 h 3000000000000001 41 387979816274983856930481294756738015363719944872334003780431616400560962988934109121646099864885118062738311640899781656576 193989908137493179181251160712301558788313564144616243978475118557050793210172076853084199459759401306979014250642621290577 [6359226368560528,6542370566218316,6746636255909909,6975900843795854,7235052663523888,7530343412855971,7869899084048943,8264479280914293,8728638220963363,9282559304506650,9955067958595578,10788811481318296]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6067 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab180 FermatRank64Midwindow.lab180) : False:=by
  exact _c.finish FermatRank64Midwindow.lab180 FermatRank64Midwindow.lab180 h 3000000000000001 42 193989908137491928465240647378369007681859972436167001890215808200280481494467054560823049932442559031369155820449890828288 96994954068746656776943017705099177151070930419222596805835584881497631152986318093281103912662802011287216746106548122523 [5882349962873444,6023503167184852,6179193253626405,6351787791183648,6544197992357979,6760044256149844,7003886124608756,7281547921648389,7600589982868506,7971007532435071,8406296745363026,8925134664601311,9554129127768154]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6065 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab180 FermatRank68Midwindow.lab355) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n6066 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6067 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6061 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab180 FermatRank64Midwindow.lab731) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6062 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6065 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6053 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab180 FermatRank64Midwindow.lab758) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n6054 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6061 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6071 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab291 FermatRank66Midwindow.lab291) : False:=by
  exact _c.finish FermatRank66Midwindow.lab291 FermatRank66Midwindow.lab291 h 3000000000000001 40 7753648531497453084632516363413821819784244100953216466827667009982564993498631581409426771514202887282070370382626368425669040612792931975168 3876824265748747783952042125801223467831278597838668969163511580765991988832182044289083081306115912540935816061207065401255956557042138543357 [7300425080594068,7578996948660435,7896159128991935,8260527197914030,8683487592868020,9180408928512348,9772549644984839,10490178478634357,11377913960721313,12504371469357614,13980801849553603]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6072 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab120 FermatRank66Midwindow.lab120) : False:=by
  exact _c.finish FermatRank66Midwindow.lab120 FermatRank66Midwindow.lab120 h 3000000000000001 41 6356661309849335511949005533294395643719187576788320317938591603106790817610696443849049700186277774339904497924502022661341184 3178330654924687776156642722011157043953267543676901679557000915355503109958638149590932170940519721727309783633003713117032707 [6509009555504610,6705077737601653,6924353533536606,7171216596612685,7451222571900675,7771526209703930,8141501323528253,8573673413767305,9085165809013422,9700022532574703,10453097694839533,11396900020035570]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6070 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab120 FermatRank66Midwindow.lab291) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6071 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6072 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6075 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab310 FermatRank66Midwindow.lab310) : False:=by
  exact _c.finish FermatRank66Midwindow.lab310 FermatRank66Midwindow.lab310 h 3000000000000001 40 121150758304647704447383068178340965934128814077394007294182297030977578023416118459522293304909420113782349537228537006651078759574889562112 60575379152324184126607740446825024597273232537496973550755219157142054158804089840117476752637948393339515601764318478197213566211193439437 [7300373235004899,7578939638164560,7896095284524500,8260455436890104,8683406092345699,9180315230545065,9772440347394006,10490048723355429,11377756545075098,12504175208443990,13980548328737794]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6076 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab141 FermatRank66Midwindow.lab141) : False:=by
  exact _c.finish FermatRank66Midwindow.lab141 FermatRank66Midwindow.lab141 h 3000000000000001 41 99322832966395867374203211457724931933112305887317504967790493798543606525167131935141401565410590224061007780070344104083456 49661416483198246504379945497874931370949527507065545125272963588406753867510737755327130802827183518823254297023210588692787 [6508969346634305,6705034003178418,6924305695929005,7171163937021040,7451164183236711,7771460928962847,8141427632330895,8573589287951789,9085068483721252,9699908121259454,10452960543131856,11396731549329868]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6074 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab141 FermatRank66Midwindow.lab310) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6075 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6076 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n6074
