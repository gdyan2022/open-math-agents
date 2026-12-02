import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash03
import FermatRank60Sets00
import FermatRank60Sets13
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank64NineGate
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank70Links0091
import FermatRank70Tree091

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2986 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab62 FermatRank62Midwindow.lab1616) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n2987 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2990 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2980 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab62 FermatRank62Midwindow.lab1628) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n2981 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2986 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2972 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab62 FermatRank60Midwindow.lab1073) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n2973 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2980 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2998 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab955 FermatRank62Midwindow.lab955) : False:=by
  exact _c.completeState row2998 (by simpa only [same2998] using h) (close2998)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2999 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab398 FermatRank62Midwindow.lab398) : False:=by
  exact _c.completeState row2999 (by simpa only [same2999] using h) (close2999)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2997 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab398 FermatRank62Midwindow.lab955) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2998 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2999 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3001 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab781 FermatRank62Midwindow.lab781) : False:=by
  exact _c.finish FermatRank62Midwindow.lab781 FermatRank62Midwindow.lab781 h 3000000000000001 40 41518666273794838489564688512975733972829487761639262347926358687131260827660437993187576334493990943101021756985184352400255746048 20759333136897516895982839539067607452513229684414870119094282198883514320675615059179644928392400309947409043803736677180937805199 [8503462540801176,8923192952407279,9412232137154790,9989292137817307,10680486987144221,11523394424528209,12574121878579398,13920333712453398,15707067207798063,18192849601167990,21887699977550313]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3002 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab129 FermatRank62Midwindow.lab129) : False:=by
  exact _c.finish FermatRank62Midwindow.lab129 FermatRank62Midwindow.lab129 h 3000000000000001 41 34038181956154201322830316141638088256502391936985985024931077872419160664621983673647708961045517797963597688602624 17019090978077194671377337395540782964290908048685068404253209124998710956065997961912605692924314020082698486465649 [7422433898762123,7706444233920538,8029436499873178,8400027783507577,8829576981874618,9333369539571031,9932474607491497,10656766396109091,11550060487127963,12679320453973274,14152270584496749,16153976304031244]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3000 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab129 FermatRank62Midwindow.lab781) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3001 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3002 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2996 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab129 FermatRank62Midwindow.lab955) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n2997 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3000 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3006 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab990 FermatRank62Midwindow.lab990) : False:=by
  exact _c.completeState row3006 (by simpa only [same3006] using h) (close3006)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3007 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab446 FermatRank62Midwindow.lab446) : False:=by
  exact _c.finish FermatRank62Midwindow.lab446 FermatRank62Midwindow.lab446 h 3000000000000001 40 292385756633959201229112291971352985859278865430257796984849448232139110916642088161925694026033273819279174942098924039569408 146192878316980102648264561387196819297813710510297561968832116927506152511290377083927645296904881135400588280909801037754641 [11648052779437243,12577735888954323,13731380980362404,15201000110729710,17137005750126658,19803283158542912,23709069516496522,29980457093018300,41700129553286526,71420281789831937,297864193521125610]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3005 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab446 FermatRank62Midwindow.lab990) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3006 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3007 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3009 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab865 FermatRank62Midwindow.lab865) : False:=by
  exact _c.finish FermatRank62Midwindow.lab865 FermatRank62Midwindow.lab865 h 3000000000000001 40 664298660380717415833035016207611743565271804186228197566821738994100173242567007891001221351903855089616348111762949638404091936768 332149330190360756262312827740051921066253888981754527200847280635652127449342022200360541936873793169012732073208781120162617569519 [6486196441036561,6685398249447992,6908744521060260,7160908128381212,7447850938655499,7777301190069369,8159459993369848,8608076416509771,9142136854977520,9788621279956414,10587204884082414]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3010 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab246 FermatRank62Midwindow.lab246) : False:=by
  exact _c.finish FermatRank62Midwindow.lab246 FermatRank62Midwindow.lab246 h 3000000000000001 41 544610911298467221165285058266209412104038270991775760398897245958706570633951738778363343376728284767417563017641984 272305455649235513118456573612274542287303735876155620639153435687944633000175223657644559795488050833252556752285969 [5868233122973232,6011929927566909,6170784373122197,6347328315525207,6544690735482280,6766784804036638,7018569972794642,7306426707859635,7638704707515151,8026546138316134,8485159535023311,9035861086060541]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3008 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab246 FermatRank62Midwindow.lab865) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3009 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3010 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3004 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab246 FermatRank62Midwindow.lab990) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3005 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3008 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3015 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1627 FermatRank62Midwindow.lab1627) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1627 FermatRank62Midwindow.lab1627 h 3000000000000001 38 178321313819487013126282374439657649054898802520672875133907883977594261314047473373776511150155247809139085270435826350090037531312241246208 89160656909743918007306050696254085473644783413028044545682558202934683451854209624556813804769956774887242454322035381098604830230625564493 [8234665239922638,8642225202660947,9118607001132718,9682850393601382,10361731799846434,11194138304144398,12238787439046159,13588714836273507,15400636480610066]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3016 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab240 FermatRank68Midwindow.lab240) : False:=by
  exact _c.finish FermatRank68Midwindow.lab240 FermatRank68Midwindow.lab240 h 3000000000000001 39 89160656909743506563141187219828824527449401260336437566953941988797130657023736686888255575077623904569542635217913175045018765656120623104 44580328454871989883487216593004721870604415628012956488537279766157846905826834821573479115624733972831808944188968870719164662487699943407 [7348346262597941,7639752300885021,7973021159157128,8357871839755531,8807284221820431,9338991870208373,9977877575598827,10759979892311924,11739534185008411,13002116909546858]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3014 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab240 FermatRank62Midwindow.lab1627) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3015 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3016 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3018 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab363 FermatRank68Midwindow.lab363) : False:=by
  exact _c.finish FermatRank68Midwindow.lab363 FermatRank68Midwindow.lab363 h 3000000000000001 39 146192878316979600614556145985676492929639432715128898492424724116069555458321044080962847013016636909639587471049462019784704 73096439158490197547428709871663905769164715266893494242272918827557615565620912573199709782036981988505764459741141948542643 [7176417395398248,7449325214793348,7760392888256617,8118225702123762,8534226636591891,9023833911049861,9608479191745338,10318808697596001,11200231862900141,12323028421933016]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3019 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab62 FermatRank66Midwindow.lab62) : False:=by
  exact _c.finish FermatRank66Midwindow.lab62 FermatRank66Midwindow.lab62 h 3000000000000001 40 73096439158489800307278072992838246464819716357564449246212362058034777729160522040481423506508318454819793735524731009892352 36548219579245124089879571950040810777242848623389231848294027806306513892892855378851115974108322474064528443738417998410257 [6528326007769841,6731319950046497,6959097306303740,7216491841536065,7509681766546965,7846692092820295,8238140426801899,8698375927758591,9247276531779629,9913195610170588,10738018045914455]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3017 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab62 FermatRank68Midwindow.lab363) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3018 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3019 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3013 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab62 FermatRank62Midwindow.lab1627) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3014 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3017 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3021 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab179 FermatRank66Midwindow.lab179) : False:=by
  exact _c.finish FermatRank66Midwindow.lab179 FermatRank66Midwindow.lab179 h 3000000000000001 40 696567632107371145024540525154912691620698447346378418491827671787477583257997942866314496680293936754449551837639946680039209106688442368 348283816053687903462153117834063126079441120867272069686947508558897322387705428438778308922689415184438940455038056492647571540878705201 [5976684760413015,6132711678300220,6306000100747354,6499582259343805,6717244765003778,6963778766572204,7245336726097404,7569952877255370,7948322231978087,8395001507199195,8930325029344671]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3022 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab353 FermatRank62Midwindow.lab353) : False:=by
  exact _c.finish FermatRank62Midwindow.lab353 FermatRank62Midwindow.lab353 h 3000000000000001 41 571065930925701564900609945256548800506404034043472259736034078578396701009066578441261121144596237928279638558786961014784 285532965462852927517265671706707238770029926588079697676634098370015047758262918463700297970999886200686100558391500364751 [5457569296653425,5571675791283128,5696894296827136,5834931071647356,5987860548416704,6158230301813487,6349204099719509,6564760195407084,6809971459976605,7091409673161470,7417743293191491,7800646092732949]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3020 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab353 FermatRank66Midwindow.lab179) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3021 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3022 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3012 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab353 FermatRank62Midwindow.lab1627) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3013 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3020 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3024 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab39 FermatRank62Midwindow.lab1588) : False:=by
  exact _c.finish FermatRank66Midwindow.lab39 FermatRank62Midwindow.lab1588 h 1219767446077951 41 136152727824616805291321264566552353026009567747943940099724311489676642658487934694590835844182071191854390754410496 68076363912309061615703381189136830041107186670692317967953572470293781960219858981194416734487876439433339093725713 [4235596065583522,4514653811720404,4850620396252765,5262880732743481,5780751567637038,6450776590676459,7351558874397330,8627106152532807,10572727178380173,13904520612830807,20923588884320662,45334135965734254]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3025 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab71 FermatRank66Midwindow.lab150) : False:=by
  exact _c.finish FermatRank62Midwindow.lab71 FermatRank66Midwindow.lab150 h 1219767446077951 42 1063693186129818791338447379426190258015699748030812032029096183513098770769436989801490905032672431186362427768832 531846593064915280670062956183292157050169568979242182955212118180156989626602718950852198349620441868235839658959 [3795676078698857,4001798270343661,4243777159582666,4531860446948260,4880612018129135,5311451773400143,5857228134188056,6571013275128283,7544498394469913,8950932384442094,11161732839014500,15143299939263328,24444268796013020]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3023 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab71 FermatRank62Midwindow.lab1588) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3024 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3025 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3011 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab71 FermatRank62Midwindow.lab1627) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3012 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3023 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n3011
