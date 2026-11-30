import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets12
import BinaryRank56Sets17
import FermatOrdinaryCountContext
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash03
import FermatRank60Sets05
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets15
import FermatRank62Extra030
import FermatRank62Sets09
import FermatRank62Sets22
import FermatRank62Tree017

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n616 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set387 FermatRank56Midwindow.set515) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n617 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n618 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n624 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab37 FermatRank58Midwindow.lab37) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n625 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab31 FermatRank58Midwindow.lab31) : False:=by
  exact c.completeState row625 (by simpa only [same625] using h) (close625)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n623 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab31 FermatRank58Midwindow.lab37) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n624 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n625 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n628 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1769 lab1769) : False:=by
  exact c.finish lab1769 lab1769 h 3000000000000001 35 272309610700741930187296194943180589607714509323028625558948736636320133359049187502423083762211926260393103237054464 136154805350371222484223714510908965844162721827130615865299465752778026172809088609993665370329579992936618566096361 [18514346051089529,21835567067882725,26966087835373578,35937856967695177,55646044734001806,134072656841747317]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n630 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1779 lab1779) : False:=by
  exact c.finish lab1779 lab1779 h 3000000000000001 35 17019350668796370636706012183948786850482156832689289097434296039770008334940574218901442735138245391274568952315904 8509675334398202225655046609325035316421468908564676965462638565246237597439177355764255857851680645710448087130381 [17615976575694003,20562449980084078,24996854000770988,32426972551937378,47436917327775891,93701354454282009]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n631 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab683 FermatRank60Midwindow.lab683) : False:=by
  exact c.finish FermatRank60Midwindow.lab683 FermatRank60Midwindow.lab683 h 3000000000000001 36 8509675334398185318353006091974393425241078416344644548717148019885004167470287109450721367569122695637284476157952 4254837667199102942569168513120912608149257268755544285100342758159691705745865315895934292351838616911972588960421 [14895293897853856,16798354505934073,19426306051405263,23290762555522681,29532898240718934,41322089630654704,71964753222006793]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n629 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab683 lab1779) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n630 c (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n631 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n627 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab683 FermatRank58Midwindow.lab64) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n628 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n629 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n633 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1767 lab1767) : False:=by
  exact c.finish lab1767 lab1767 h 3000000000000001 36 223247153854062906389505564214168945664821105309744830456676663604417324380501337164161572096580780032 111623576927031755723036948569737868431523204665871161918507327346780544837396978997071654477101733911 [13282886195070735,14724931899369631,16637407042013784,19295375645044378,23240258352827798,29705218543708015,42238390076121455]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n634 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set396 lab1777) : False:=by
  exact c.finish FermatRank56Midwindow.set396 lab1777 h 2325376196328721 37 6976473557939465824672048881692779552025659540929525951771145737638041386890666786380049128018149376 3488236778969744202709028506713845457900838502511335282013323760725674511298228451053223211175770971 [11431399190744360,12826628301520682,14726776698413082,17466483378210217,21759953368951965,29452114565269174,47222158198986113,132489210056229597]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n632 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set396 FermatRank60Midwindow.lab1249) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n633 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n634 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n626 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set396 FermatRank58Midwindow.lab64) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n627 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n632 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n622 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set396 FermatRank56Midwindow.set698) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n623 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n626 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n637 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab36 FermatRank58Midwindow.lab36) : False:=by
  exact c.finish FermatRank58Midwindow.lab36 FermatRank58Midwindow.lab36 h 3000000000000001 36 4155178311396046513385332824660284980461184353917680455664364470386531339015813218743144916492533639848088567808 2077589155698029229625155145563223467046680866763888276845829375929499498995312177015369500020611708938964200021 [12522024942724832,13770847341466754,15396683931583405,17600615985911927,20757640307881311,25656565750092609,34288285758332986]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n638 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab30) : False:=by
  exact c.finish FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab30 h 3000000000000001 37 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120584059731785543588831810927332978084981408719385506652072660222706469146373093190571 [10014174701694523,10709729455477906,11558417779407600,12617066037220408,13974586448515548,15778344885616494,18291645469917951,22035662579474120]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n636 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab36) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n637 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n638 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n639 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank58Midwindow.lab63) : False:=by
  exact c.finish FermatRank56Midwindow.set380 FermatRank58Midwindow.lab63 h 1219767446077951 38 12994694631433982075512500259453020155477634707334499716332453745674419006129106108807118848 6497347315717035150973471448736295585299288409915545097838208631959049330507152509039278939 [5596943808440388,6198079363365411,6990613249941546,8083263366648851,9686317219060599,12266392249706302,17108190112825651,29506365219686164,129986971926524544]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n635 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set693) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n636 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n639 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n621 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set698) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n622 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n635 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n615 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set699) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n616 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n621 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n643 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab785 FermatRank58Midwindow.lab48) : False:=by
  exact c.finish lab785 FermatRank58Midwindow.lab48 h 1604910353022967 36 7925252741573551034883601676648849086129179612123076383692350257080983526511385207484216771618577368219648 3962626370786793925286181897817563547594704004360303654519843468197293551829257784160011897701498034612287 [7749660763924486,8701539241657087,10002385553771698,11887174105057881,14862888129736103,20262420314034281,33081981680035397]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n644 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab26 lab1765) : False:=by
  exact c.finish FermatRank58Midwindow.lab26 lab1765 h 1604910353022967 37 6497347315716991037756250129726510077738817353667249858166226872837209503064553054403559424 3248673657858513273506770510773606331767433164626940266697369170047490288288023280052083137 [6770117682613244,7434782594678817,8295770262690824,9455134660321704,11100489077674770,13618445566213879,17953670076332892,27184286888203276]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n642 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab48) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n643 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n644 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n645 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set384 FermatRank58Midwindow.lab51) : False:=by
  exact c.finish FermatRank56Midwindow.set384 FermatRank58Midwindow.lab51 h 1219767446077951 38 793133217250609257538604752163880624723976727742584211201931991313135925667059699023872 396566608625308772848774515631292613984503464416410290474106467808116933128748206898627 [3636400129165832,3842133295415389,4086155072587975,4380250872633347,4741595916107838,5196234125245592,5785650997346280,6580209375421930,7709569441062355]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n641 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set384 FermatRank56Midwindow.set516) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n642 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n645 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n648 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab458 FermatRank58Midwindow.lab57) : False:=by
  exact c.finish FermatRank60Midwindow.lab458 FermatRank58Midwindow.lab57 h 1219767446077951 37 1703240614731314898601574434007026257818764536359747546819127377353037447971354195893566681645056 851620307365664182386759323197223823734201164813393536934115306275159227532764648855295894957879 [4679867671832633,5080169268712723,5585210678829273,6242287515590848,7132216192383924,8405426434915078,10377485990913188,13841420380220363]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n649 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank60Midwindow.lab1240) : False:=by
  exact c.finish FermatRank58Midwindow.lab24 FermatRank60Midwindow.lab1240 h 1219767446077951 38 3172532869002437030154419008655522498895906910970336844807727965252543702668238796095488 1586266434501236691988343857542016633738552195963366395069753829000522908224304058150711 [3316191847201428,3477738266984481,3666260285225317,3889130146539940,4156675724536365,4483826703490179,4892998921009554,5419459074093629,6122074571457747]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n647 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank58Midwindow.lab57) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n648 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n649 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n652 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab474 FermatRank60Midwindow.lab723) : False:=by
  exact c.finish FermatRank60Midwindow.lab474 FermatRank60Midwindow.lab723 h 1219767446077951 37 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369202734231332017725628080089998000241381926475503852067966356483146237963304661 [4341776028849171,4674092490749514,5085582012661575,5608364849888860,6294653101976226,7235372599889659,8604208985192962,10779503855122638]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n653 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab27 FermatRank60Midwindow.lab1254) : False:=by
  exact c.finish FermatRank58Midwindow.lab27 FermatRank60Midwindow.lab1254 h 1219767446077951 38 49570826078163078596162797010242539045248545483911513200120749457070995354191231188992 24785413039081827218206151046638282653022554539186296124160806367398073930348737107749 [3271204804786038,3426977280742332,3608350340943590,3822200042285384,4078107035896557,4389831353049097,4777870338496616,5274157278922681,5931329609652612]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n651 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab27 FermatRank58Midwindow.lab65) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n652 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n653 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n651
