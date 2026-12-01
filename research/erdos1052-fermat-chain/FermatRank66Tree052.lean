import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash03
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets10
import FermatRank60Sets13
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets12
import FermatRank62Sets15
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets06
import FermatRank64Sets07
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Extra236
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Tree051

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1715 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab303 FermatRank60Midwindow.lab303) : False:=by
  exact _c.finish FermatRank60Midwindow.lab303 FermatRank60Midwindow.lab303 h 3000000000000001 38 1378318105020214805280926215213453647100996252053730954466981627320473966362942513592698323015117486363246592 689159052510109568547572192901149139703891538948584225664869882646539969021262090209838663190384247123224553 [12091028228096030,13169636686381260,14538643361361999,16333569379324768,18789795247522259,22355307681769790,28000758728852500,38295582613922550,63004097291240040]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1713 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab303 FermatRank62Midwindow.lab791) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1714 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1715 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1705 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab303 FermatRank62Midwindow.lab1590) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1706 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1713 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1703 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab303 FermatRank60Midwindow.lab1067) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1704 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1705 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1719 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab962 FermatRank62Midwindow.lab962) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1720 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab412 FermatRank62Midwindow.lab412) : False:=by
  exact _c.completeState row1720 (by simpa only [same1720] using h) (close1720)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1718 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab412 FermatRank62Midwindow.lab962) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1719 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1720 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1723 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1208 FermatRank62Midwindow.lab1208) : False:=by
  exact _c.completeState row1723 (by simpa only [same1723] using h) (close1723)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1724 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab616 FermatRank62Midwindow.lab616) : False:=by
  exact _c.finish FermatRank62Midwindow.lab616 FermatRank62Midwindow.lab616 h 3000000000000001 37 2822795479081399921215336888757153069262840324206040994748378372752330683111306267837846165534960612071929020416 1411397739540703749801333409138096061546689136102920711262363224974590884667382009630835257429262512564975643831 [13781749095025923,15310179810966390,17343532190190463,20181514583016943,24419542033027636,31432845802700814,45274639961961530,85378456932097904]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1722 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab616 FermatRank62Midwindow.lab1208) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1723 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1724 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1726 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab841 FermatRank62Midwindow.lab841) : False:=by
  exact _c.finish FermatRank62Midwindow.lab841 FermatRank62Midwindow.lab841 h 3000000000000001 37 6724910219374039377325753866186477841168346564487874083765699624992914021091607541902840050128843581627646248356127321358336 3362455109687030016982076537579611077415492151432884117393682927377764465294381672525106356075079133247792151319610979630537 [12045603612171892,13146714422024247,14553054286957303,16411958696528854,18983772571629821,22775907155931540,28927082374544082,40632415538302727]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1727 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab370 FermatRank60Midwindow.lab370) : False:=by
  exact _c.finish FermatRank60Midwindow.lab370 FermatRank60Midwindow.lab370 h 3000000000000001 38 5513272420080859221123704860853814588403985008214923817867926509281895865451770054370793292060469945452986368 2756636210040440337979977679117150202540026778182016254603024204923078530410642536529103564639729679488888887 [9764901000268253,10398647110533902,11163407406375498,12104492178782001,13290827847261725,14832648360345389,16917892922298915,19895322721079121,24493358175502383]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1725 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab370 FermatRank62Midwindow.lab841) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1726 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1727 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1721 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab370 FermatRank62Midwindow.lab1208) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1722 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1725 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1717 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab370 FermatRank60Midwindow.lab866) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1718 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1721 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1732 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1610 FermatRank62Midwindow.lab1610) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1610 FermatRank62Midwindow.lab1610 h 3000000000000001 35 1805204341296730294814394799613530160327920682804335886146227775994001872020519288283727976551398985586890442884166287902883463561216 902602170648366518781024200390871701883262507821525021982796390759128682014697270593402713525500658488053438064330938270680788408539 [23036079116658384,28667248279196268,38701092118370648,61614794925589077,166646553821024235]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1733 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab501 FermatRank64Midwindow.lab501) : False:=by
  exact _c.finish FermatRank64Midwindow.lab501 FermatRank64Midwindow.lab501 h 3000000000000001 36 902602170648365147407197399806765080163960341402167943073113887997000936010259644141863988275699492793445221442083143951441731780608 451301085324183571997062301972376729115929885744875815472810416001201283837294040742749614121356868324321155812833258005710649833161 [16274612289905547,18629894439269000,22001237817977192,27226953074896515,36417396323129490,56842394407912988,141486567291716444]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1731 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab501 FermatRank62Midwindow.lab1610) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1732 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1733 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1735 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab709 FermatRank64Midwindow.lab709) : False:=by
  exact _c.finish FermatRank64Midwindow.lab709 FermatRank64Midwindow.lab709 h 3000000000000001 36 1479957796136629001894146546732710268377676027897336821054637800293573949187060540552168690435993429381967522255863808 739978898068316231894010460251700874214167356107367750169380210910855318230869712587810929788962582872599483825565989 [15389980916314607,17448954359385353,20328636073212869,24641868024295209,31813861745548735,46095453361082170]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1736 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab543 FermatRank62Midwindow.lab543) : False:=by
  exact _c.finish FermatRank62Midwindow.lab543 FermatRank62Midwindow.lab543 h 3000000000000001 37 739978898068314500947073273366355134188838013948668410527318900146786974593530270276084345217996714690983761127931904 369989449034158372230734728674353165415627416365366946134840277728681364847693762497336756797596130299735626703910711 [12203718984418966,13340599836034187,14797927943312917,16733414386194459,19428572310101142,23439857696639997,30042757588232772,42947373159336094]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1734 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab543 FermatRank64Midwindow.lab709) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1735 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1736 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1730 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab543 FermatRank62Midwindow.lab1610) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1731 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1734 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1738 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab387 FermatRank62Midwindow.lab1842) : False:=by
  exact _c.finish FermatRank64Midwindow.lab387 FermatRank62Midwindow.lab1842 h 2887385612654527 37 7051579458190352714118729685990352188780940167204437055258702249976569812580153469858312408403902287448790792516274562120638529536 3525789729095189040704396136923894417691618354789862690903397322222462261696756653397235381551327706913359604485694029269149696023 [10285231071561582,11073321152506808,12049341327735121,13289612977294685,14918255016780935,17151547217969557,20402967462975872,25574297249804131]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1739 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab289 FermatRank64Midwindow.lab810) : False:=by
  exact _c.finish FermatRank62Midwindow.lab289 FermatRank64Midwindow.lab810 h 2887385612654527 38 5781085141158707038649009948174649485850296983973971957244678907396773239011955236531908947015599333523310633811968 2890542570579366287485888482588739234630585101474477251837036111524912314939152928939057348467389125207870283485673 [8602696534200082,9088931492248458,9665593300500856,10360493577983649,11214151703154040,12287988910352781,13679801480640871,15555368039950564,18219946456840450]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1737 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab289 FermatRank62Midwindow.lab1842) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1738 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1739 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1729 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab289 FermatRank62Midwindow.lab1889) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1730 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1737 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1743 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab255 FermatRank64Midwindow.lab753) : False:=by
  exact _c.finish lab255 FermatRank64Midwindow.lab753 h 1443671237959933 36 860788508079877040297696494871869163669548360254447882722009551999092994699725765363563526416491978448338719789584297133867008 430394254039940481875632213926738423751345967123181344228370671820751025901149186007195766608340533705896894462872198367230537 [7898242136506671,9054929833747153,10716697155475248,13306769269784145,17904478651943650,28321266016606718,74644439566339089]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1744 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab270 lab350) : False:=by
  exact _c.finish FermatRank64Midwindow.lab270 lab350 h 1443671237959933 37 705698869770349980303834222189288267315710081051510248687094593188082670777826566959461541383740153017982255104 352849434885176887707247263551802309954597218574982805733308763128798794410927565600951078294461054342456488887 [6880130915446149,7683891262190849,8766551942791559,10303750931619962,12657787364070284,16715313091878624,25373777008278226,56704849494989039]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1742 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab270 FermatRank64Midwindow.lab753) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1743 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1744 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1745 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab175 FermatRank64Midwindow.lab726) : False:=by
  exact _c.finish FermatRank64Midwindow.lab175 FermatRank64Midwindow.lab726 h 1219767446077951 38 1378318105020214805280926215213453647100996252053730954466981627320473966362942513592698323015117486363246592 689159052510111940465529402725430215009335558890179260146180457389962684682296799729211769442886440779724599 [5771056312835199,6418312974338346,7280189374529297,8484647100280956,10286604458470734,13277321291824184,19212149470492684,36652371627437755,1155807393440006097]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1741 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab175 FermatRank64Midwindow.lab753) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1742 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1745 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1747 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab244 FermatRank64Midwindow.lab565) : False:=by
  exact _c.finish FermatRank64Midwindow.lab244 FermatRank64Midwindow.lab565 h 1219767446077951 38 5513272420080859221123704860853814588403985008214923817867926509281895865451770054370793292060469945452986368 2756636210040448254138033864828218289453383180294619040981681653159706272172375570209947632323963577825428841 [5618673958371306,6225462840593264,7026440186099386,8132581730743767,9759323635616208,12387296335278284,17351780232657997,30262716364332663,146674617952589984]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n1747
