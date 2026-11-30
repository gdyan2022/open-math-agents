import BinaryChildSieveClash01
import BinaryChildSieveSets12
import BinaryChildSieveSets25
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash02
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets05
import FermatRank60Sets12
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets09
import FermatRank62Sets11
import FermatRank62Sets18
import FermatRank64Extra413
import FermatRank64Extra414
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets08
import FermatRank64Tree108

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3508 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatWindowSuccessorSieve.s1021) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n3509 c card cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3510 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3543 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab980 FermatRank60Midwindow.lab980) : False:=by
  exact c.finish FermatRank60Midwindow.lab980 FermatRank60Midwindow.lab980 h 3000000000000001 34 1721603285340298510436710668469778118268163784362663296202158813762346117969846419819087610801929772691918172572326235390083072 860801642670150715068588689979168206668755277932359552932086944920339117618071007325233284114036263232758006641526959955680513 [20048122185457855,24218653059443813,31090516403171284,44545386363791586,82738968941966595]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3544 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab902 FermatRank62Midwindow.lab902) : False:=by
  exact c.finish FermatRank62Midwindow.lab902 FermatRank62Midwindow.lab902 h 3000000000000001 35 53800102666884328451147208389680566195880118261333228006317462930073316186557700619346487837560305396622442892885194855940096 26900051333442228478980089800618596070594995090600093766798144622292387564986249069559988718934198995145297886275746730866137 [14652947573781878,16542882278824933,19164528236807797,23044827945537074,29376519012730387,41555203678257512]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3542 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab902 FermatRank60Midwindow.lab980) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n3543 c card cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3544 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3546 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1501 FermatRank62Midwindow.lab1501) : False:=by
  exact c.finish FermatRank62Midwindow.lab1501 FermatRank62Midwindow.lab1501 h 3000000000000001 35 1411419275761090901464000958850689244844656115169458836920352732964092223961377554895697968678777417246688935936 705709637880547226119496021667008296500962950122717892249004129022834240123352214364128763321773437461506449663 [13912364139004645,15579075346120927,17846701657533613,21111691010920856,26217540368042715,35332311000937112]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3547 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab435 FermatRank60Midwindow.lab435) : False:=by
  exact c.finish FermatRank60Midwindow.lab435 FermatRank60Midwindow.lab435 h 3000000000000001 36 44106852367534090670750029964084038901395503599045588653761022905127881998793048590490561521211794288959029248 22053426183767116092167997844826897003933398663802740483661061076432863082834915205131588864996636835584104487 [11220454024928793,12173519319061426,13376559807456336,14942767038393472,17065820336258140,20106895365646587,24825675789028544]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3545 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab435 FermatRank62Midwindow.lab1501) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n3546 c card cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3547 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3541 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab435 FermatRank60Midwindow.lab980) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3542 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3545 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3548 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab964) : False:=by
  exact c.finish FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab964 h 1219767446077951 37 82155414610233326760586406968690527419365017859350123729111669408395666626827881840040090533367906304 41077707305116941112701418707748208353656674515032715182638979815019550177720780760710722059280799783 [5472444429717142,6059261222385034,6833948763100082,7903922598391344,9477766035944621,12021015374423766,16827922106481181,29344217268081463]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3540 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab980) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3541 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3548 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3552 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab334 FermatRank60Midwindow.lab989) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3554 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab739 FermatRank62Midwindow.lab1510) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3556 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1488 FermatRank62Midwindow.lab1488) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3557 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank60Midwindow.lab149) : False:=by
  exact c.completeState row3557 (by simpa only [same3557] using h) (close3557)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3555 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank62Midwindow.lab1488) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n3556 c card cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3557 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3553 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank62Midwindow.lab1510) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3554 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3555 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3551 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank60Midwindow.lab989) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3552 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3553 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3561 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab914 FermatRank60Midwindow.lab991) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3563 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1502 FermatRank62Midwindow.lab1502) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3564 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab349 FermatRank62Midwindow.lab349) : False:=by
  exact c.completeState row3564 (by simpa only [same3564] using h) (close3564)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3562 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab349 FermatRank62Midwindow.lab1502) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n3563 c card cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3564 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3560 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab349 FermatRank60Midwindow.lab991) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3561 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3562 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3567 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1512 FermatRank62Midwindow.lab1512) : False:=by
  exact c.finish FermatRank62Midwindow.lab1512 FermatRank62Midwindow.lab1512 h 3000000000000001 34 664318933321653001893862028241437339496902462840535702097943476323807461819790070170035929327264945730619022066371812184000982679552 332159466660827216107024013902414736829511668997136772232101097368286585430376679451721834992303014595700304417946581182176932362157 [15791459810204444,18134566688733843,21528585587581384,26884925920128544,36597453250804432]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3568 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab355 lab355) : False:=by
  exact c.finish lab355 lab355 h 3000000000000001 35 20759966666301656309183188382544916859278201963766740690560733635118983181868439692813622791477029554081844439574119130750030708736 10379983333150857693335587199557556155766001677504036724979251259796308631925768291935697456169411387255541112146496556838450614693 [12299081394465238,13532835716263902,15144045214484478,17337210509487034,20497119258359764,25443688780119003]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3566 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab355 FermatRank62Midwindow.lab1512) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n3567 c card cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3568 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3570 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab692 lab692) : False:=by
  exact c.finish lab692 lab692 h 3000000000000001 35 544627531631302608602442343993872872959008355636698212684839579862503435667480670207101490494509369242168664759730176 272313765815652113860339994657381087301106866776413535191209624958786286509251805062552183849536847954577283892391507 [11773052247757648,12880946531282271,14309102901822959,16219852730838195,18907539727631286,22966960055467635]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3571 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab183 FermatRank60Midwindow.lab183) : False:=by
  exact c.finish FermatRank60Midwindow.lab183 FermatRank60Midwindow.lab183 h 3000000000000001 36 17019610363478206518826323249808527279969011113646819146401236870703232364608770943971921577953417788817770773741568 8509805181739134452694550703590070425498511047954301848354268569662454364806855414097219864470066371651826301002843 [9821120860015336,10503457559657886,11337480117449525,12380094145646279,13720738048138920,15508508562260583,18011858395123040]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3569 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab183 lab692) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n3570 c card cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3571 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3565 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab183 FermatRank62Midwindow.lab1512) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3566 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3569 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3559 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab183 FermatRank60Midwindow.lab991) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3560 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3565 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3573 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab317 FermatRank60Midwindow.lab986) : False:=by
  exact c.finish FermatRank62Midwindow.lab317 FermatRank60Midwindow.lab986 h 1219767446077951 36 739990189250230826546758134713910162801115065309965234691297893660277983916262715501155696602658854533432048844013568 369995094625117881687034734537406868823252995545000401631772780938950729620334886729967294407847183357461772555262187 [5396106676011750,5981220707727871,6756998599945421,7834773660657513,9433508702689230,12051308961373484,17118340974611964]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3574 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab85 FermatRank62Midwindow.lab1509) : False:=by
  exact c.finish FermatRank60Midwindow.lab85 FermatRank62Midwindow.lab1509 h 1219767446077951 37 1378339136485440333460938436377626215668609487470174645430031965785246312462282768452830047537868571529969664 689169568242727212936013354640301006405155514862282461297736506378096073245908435484102609915780659082959083 [3618866049997690,3828008123543389,4077096567092628,4378784458712912,4751699549913054,5224442765974610,5843294088812716,6688369196532251]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n3574
