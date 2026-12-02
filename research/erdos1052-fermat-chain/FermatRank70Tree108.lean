import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank62Sets00
import FermatRank62Sets04
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets09
import FermatRank66Sets00
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets04
import FermatRank70Tree107

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3508 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab127 FermatRank66Midwindow.lab289) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3509 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3510 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3512 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab220 FermatRank68Midwindow.lab220) : False:=by
  exact _c.finish FermatRank68Midwindow.lab220 FermatRank68Midwindow.lab220 h 3000000000000001 39 87070954013421393128067565644364086452587305918297302311478458973434697907249742858289312085036742094306193979704993335004901138336055296 43535477006710910610922436725088434729664732213979276545435846448283614667065753371804601401328176436897017548825736062369159458812903809 [7932297516396375,8291014629240301,8706001865573096,9191626279444980,9767600892523841,10461726265165758,11314512039539120,12387376532426221,13778135043955545,15652650371763140]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3513 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab133 FermatRank64Midwindow.lab133) : False:=by
  exact _c.finish FermatRank64Midwindow.lab133 FermatRank64Midwindow.lab133 h 3000000000000001 40 71383241365712695612576243157068600063300504255434032467004259822299587626133322305157640143074529741034954819848370126848 35691620682856552549011941410133686159061012720447952947634419871263365397014295113219425994549463456656222585330357189759 [6972969787051240,7218073973525756,7495408969082039,7811779637993086,8176051471218961,8599994461554221,9099578679263559,9697031256046737,10424233524078885,11328601047495332,12483857352161978]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3511 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab133 FermatRank68Midwindow.lab220) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3512 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3513 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3507 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab133 FermatRank66Midwindow.lab289) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n3508 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3511 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3499 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab133 FermatRank62Midwindow.lab1691) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3500 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3507 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3517 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab380 FermatRank66Midwindow.lab380) : False:=by
  exact _c.finish FermatRank66Midwindow.lab380 FermatRank66Midwindow.lab380 h 3000000000000001 38 2786270528429484580098162100619650766482793789385513673967310687149910333031991771465257986721175747017798207350559786720156836426753769472 1393135264214748719242096984452594208913073209264400530815302715572662431040125852431184937434311906003347932790954326425429877950051707317 [8234181165343120,8641677617812688,9117980453401664,9682123726811662,10360875197264350,11193108257386477,12237517709417080,13587099090826953,15398491985238309]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3518 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab241 FermatRank68Midwindow.lab241) : False:=by
  exact _c.finish FermatRank68Midwindow.lab241 FermatRank68Midwindow.lab241 h 3000000000000001 39 1393135264214742290049081050309825383241396894692756836983655343574955166515995885732628993360587873508899103675279893360078418213376884736 696567632107374842118457730427510971817313284676198409932525175253728544728213289823929785112193440649168876295126476742167996155311527783 [7347970665760959,7639335641872936,7972555092291524,8357345469828903,8806683026156506,9338296016055049,9977059193187637,10758998454392989,11738328247154599,13000588339568852]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3516 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab241 FermatRank66Midwindow.lab380) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3517 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3518 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3520 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab364 FermatRank68Midwindow.lab364) : False:=by
  exact _c.finish FermatRank68Midwindow.lab364 FermatRank68Midwindow.lab364 h 3000000000000001 39 2284263723702806259602439781026195202025616136173889038944136314313586804036266313765044484578384951713118554235147844059136 1142131861851409336988419491911091650087464052593212608538176382454875782814903743778861577933115184270857865690126546414667 [7176059168163215,7448929067508532,7759951347812446,8117729083867357,8533662140318855,9023184228042799,9607720281228045,10317906086516380,11199134173995929,12321655345354792]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3521 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab64 FermatRank66Midwindow.lab64) : False:=by
  exact _c.finish FermatRank66Midwindow.lab64 FermatRank66Midwindow.lab64 h 3000000000000001 40 1142131861851403129801219890513097601012808068086944519472068157156793402018133156882522242289192475856559277117573922029568 571065930925705064059291261802559336928345915048545177773645903729992702958688920966330679589187034136105447265054261025433 [6528036970427914,6731004779929786,6958751581807573,7216110022959727,7509256809048694,7846214884209460,8237598949289815,8697753970044204,9246551640003012,9912335691278447,10736975454025572]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3519 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab64 FermatRank68Midwindow.lab364) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3520 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3521 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3515 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab64 FermatRank66Midwindow.lab380) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3516 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3519 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3524 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab284 FermatRank66Midwindow.lab284) : False:=by
  exact _c.finish FermatRank66Midwindow.lab284 FermatRank66Midwindow.lab284 h 3000000000000001 39 89160656909743506563141187219828824527449401260336437566953941988797130657023736686888255575077623904569542635217913175045018765656120623104 44580328454872006200224393334668919114122400454415156840808939748689308082101223819596527188721045817873714788414922322100454985948765447919 [6874276703673884,7116117113802114,7390160034446449,7703296173274347,8064533203316262,8485876366217692,8983688533996607,9580864681279357,10310452795816872,11221983708922463]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3525 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab121 FermatRank68Midwindow.lab121) : False:=by
  exact _c.finish FermatRank68Midwindow.lab121 FermatRank68Midwindow.lab121 h 3000000000000001 40 73096439158489800307278072992838246464819716357564449246212362058034777729160522040481423506508318454819793735524731009892352 36548219579245137466804189184758801771613494182001733267955835114752589305511884214232890998418544227696982533932713954884369 [6160335783432807,6331354643584282,6521941486173301,6735658561157431,6976988628770048,7251652827184333,7567070029993382,7933037058230462,8362764420694381,8874505066066113,9494214049774040]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3523 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab121 FermatRank66Midwindow.lab284) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3524 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3525 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3527 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab207 FermatRank68Midwindow.lab207) : False:=by
  exact _c.finish FermatRank68Midwindow.lab207 FermatRank68Midwindow.lab207 h 3000000000000001 40 10883869251677674141008445705545510806573413239787162788934807371679337238406217857286164010629592761788274247463124166875612642292006912 5441934625838873493072470365858896144834895662220271085799006329597837524566515758129722014861471999563739813237696123445891488405334969 [5976442505490200,6132450070030674,6305716221068204,6499272533121190,6716904758386109,6963402904977246,7244917891420147,7569481818702886,7947786680532270,8394384802205548,8929603909058198]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3528 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab355 FermatRank62Midwindow.lab355) : False:=by
  exact _c.finish FermatRank62Midwindow.lab355 FermatRank62Midwindow.lab355 h 3000000000000001 41 8922905170714086951572030394633575007912563031929254058375532477787448453266665288144705017884316217629369352481046265856 4461452585357076993667611667942080942949794473065804099865322880742986922352836086876019225269108735448894344570595598919 [5457372223037546,5571465256052904,5696668548774464,5834688019602293,5987597671730701,6157944530451283,6348891651059777,6564416348141858,6809590234568556,7090983369982874,7417261807682194,7800095869698628]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3526 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab355 FermatRank68Midwindow.lab207) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3527 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3528 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3522 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab355 FermatRank66Midwindow.lab284) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n3523 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3526 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3514 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab355 FermatRank64Midwindow.lab772) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3515 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3522 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3498 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab355 FermatRank62Midwindow.lab1691) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3499 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3514 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3532 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab226 FermatRank66Midwindow.lab383) : False:=by
  exact _c.finish lab226 FermatRank66Midwindow.lab383 h 1443671237959933 39 20759333136897419244782344256487866986414743880819631173963179343565630413830218996593788167246995471550510878492592176200127873024 10379666568448783151656619364451322223295575626623561237989850671425553051513506796428996496315707256775919964647650997518631377567 [5505386103169867,5945588474484184,6492805872275631,7191461757262909,8114515955057810,9390762118294866,11270873148552139,14316248469591531,20096671855788646,35299703733538476]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3533 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab67 lab350) : False:=by
  exact _c.finish FermatRank66Midwindow.lab67 lab350 h 1443671237959933 40 17019090978077100661415158070819044128251195968492992512465538936209580332310991836823854480522758898981798844301312 8509545489038617588455111208807959816184327279539625246091751610714371304599246403288730366667735643080774024472417 [5060856660397670,5408312519991623,5829612758483491,6351097477538928,7013324518829675,7882158898778891,9072159950192059,10801784175960540,13545705295387170,18566277384775780,30705759162167530]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3531 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab67 FermatRank66Midwindow.lab383) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3532 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3533 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3535 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab94 FermatRank66Midwindow.lab288) : False:=by
  exact _c.finish lab94 FermatRank66Midwindow.lab288 h 1219767446077951 40 1089221822596934442330570116532418824208076541983551520797794491917413141267903477556726686753456569534835126035283968 544610911298471724845091078211247380142462035205430758370564256678449333080858726103731852465860097924092527173110681 [4837030470687594,5235104454418538,5731627391914665,6368274258948576,7214106646913539,8392491469889292,10147539060852762,13039676356129764,18703505139643965,34789211426239447,421038199379474460]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3536 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab18 lab201) : False:=by
  exact _c.finish FermatRank66Midwindow.lab18 lab201 h 1219767446077951 41 132961648266227348917305922428273782251962468503851504003637022939137346346179623725186363129084053898295303471104 66480824133114292009478092649043695082698864660796795122859891246427965698708700658583541147988347009600905493631 [4413748113570353,4722924453867512,5098372193232132,5563956830176744,6156566241168490,6936395925492239,8008811058660137,9576498106404076,12085566057423007,16747775287541538,28417603355612547,110682839174001177]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3534 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab18 FermatRank66Midwindow.lab288) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n3535 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3536 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3530 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab18 FermatRank62Midwindow.lab1680) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3531 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3534 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3538 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab40 FermatRank66Midwindow.lab361) : False:=by
  exact _c.finish FermatRank66Midwindow.lab40 FermatRank66Midwindow.lab361 h 1219767446077951 41 2127386372259637582676894758852380516031399496061624064058192367026197541538873979602981810065344862372724855537664 1063693186129829088033931812557233394140996414480512930462940260671932064632951948278350223860538365015788337273497 [4235477362349514,4514515580823620,4850456735394789,5262683000884518,5780506560922341,6450463024003926,7351139988638807,8626512337784901,10571808313034733,13902881758406186,20919758338562668,45315558736755757]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3540 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab78 FermatRank66Midwindow.lab278) : False:=by
  exact _c.finish lab78 FermatRank66Midwindow.lab278 h 1219767446077951 41 136152727824616805291321264566552353026009567747943940099724311489676642658487934694590835844182071191854390754410496 68076363912309086532167131109649408431802934828663610296884879210191059894484550442796618844677765567978721472527121 [4081277951650099,4335552420932067,4639423861741496,5008971470343168,5468066989305958,6053746188768115,6826733977430074,7893989903196757,9463055441973878,11996622838130799,16778623809535798,29189678528019840]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3541 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab75 lab138) : False:=by
  exact _c.finish FermatRank62Midwindow.lab75 lab138 h 1219767446077951 42 16620206033278418614663240303534222781495308562981438000454627867392168293272452965648295391135506737286912933888 8310103016639301262724159326902774520442342229094690348132918670330547711226511217281379082614134268194255168071 [3795583021954456,4001692309712879,4243655018389571,4531717589047181,4880441967067251,5311244932054234,5856969615396659,6570678614954230,7544044259246311,8950273786811489,11160676747188086,15141293383137441,24438866649426822]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n3541
