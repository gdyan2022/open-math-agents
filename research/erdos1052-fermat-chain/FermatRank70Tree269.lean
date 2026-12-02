import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets03
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets13
import BinaryChildSieveSets14
import BinaryChildSieveSets15
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryRank56Clash06
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets04
import BinaryRank56Sets10
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Sets00
import FermatRank60Sets07
import FermatRank62Clash00
import FermatRank62Sets00
import FermatRank62Sets08
import FermatRank62Sets09
import FermatRank64NineGate
import FermatRank70Tree264
import FermatRank70Tree266
import FermatRank70Tree268

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8640 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s287 FermatWindowSuccessorSieve.s631) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:10427556104353∈X
  · exact n8641 _c _card _cover (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8642 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8638 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s287 FermatWindowSuccessorSieve.s633) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6269183097343∈X
  · exact n8639 _c _card _cover (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8640 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8645 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s340 FermatWindowSuccessorSieve.s632) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8646 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s306 FermatWindowSuccessorSieve.s653) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8644 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s306 FermatWindowSuccessorSieve.s654) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n8645 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8646 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8647 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s697) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8643 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s700) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6269183097343∈X
  · exact n8644 _c _card _cover (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8647 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8637 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s703) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n8638 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8643 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8652 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab5 FermatWindowSuccessorSieve.s555) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8655 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab29 FermatRank62Midwindow.lab720) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8657 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab711 FermatRank62Midwindow.lab711) : False:=by
  exact _c.finish FermatRank62Midwindow.lab711 FermatRank62Midwindow.lab711 h 3000000000000001 40 7739504630442920932503517262352391685673026964963941780949560797930647975108774616683805441033766961152 3869752315221473669343560775917972674888141994943894592423669156284634664007206144903388885639488290027 [11723776137322204,12668356534176367,13842326229330277,15340793706668633,17319877349177959,20054969804864935,24081537382435089,30597012835872338,42941300577939488,75266468972059880,381987219398810049]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8658 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab12 FermatRank62Midwindow.lab12) : False:=by
  exact _c.finish FermatRank62Midwindow.lab12 FermatRank62Midwindow.lab12 h 3000000000000001 41 6345065738004874060308838017311044997791813821940673689615455930505087405336477592190976 3172532869002450455356676866479075025641593994155593080966063526202886583739967210777877 [9688781228824149,10260711693577280,10939594074971592,11758523019686688,12765817687048267,14034914097507948,15683122790602917,17910148391005252,21085834459004531,25980386159681783,34507129935914306,53094363310087131]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8656 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab12 FermatRank62Midwindow.lab711) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8657 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8658 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8654 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab12 FermatRank62Midwindow.lab720) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n8655 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8656 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8661 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab716 FermatRank62Midwindow.lab716) : False:=by
  exact _c.finish FermatRank62Midwindow.lab716 FermatRank62Midwindow.lab716 h 3000000000000001 40 4155178311396046513385332824660284980461184353917680455664364470386531339015813218743144916492533639848088567808 2077589155698030345833010972384080144373857458022296869212649293562220979572183265324643265119010643092497640381 [11722657782010457,12667017239247946,13840685151172384,15338723653400838,17317165501379835,20051230066838605,24075986838028875,30587781612460333,42922552491456986,75207033666473912,380410601757220854]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8662 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab22 FermatRank62Midwindow.lab22) : False:=by
  exact _c.finish FermatRank62Midwindow.lab22 FermatRank62Midwindow.lab22 h 3000000000000001 41 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120584974830691827637981482674894377748712419377651936252210516437562970800762618468931 [9688036038459449,10259855040635619,10938595353586088,11757338821468988,12764384202639431,14033133326396855,15680835718294669,17907078017675314,21081449924197859,25973522232563938,34494631811279332,53063794983750940]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8660 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab22 FermatRank62Midwindow.lab716) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8661 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8662 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8663 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab7 FermatRank62Midwindow.lab701) : False:=by
  exact _c.finish FermatRank60Midwindow.lab7 FermatRank62Midwindow.lab701 h 1219767446077951 42 48409009841956131441565231455314979536375532699132337109492919391670893900577374208 24204504920978512116280232153734599882985745652028597815322336518722526702704698813 [2277328539622998,2326527133665534,2380526583862391,2440065644158487,2506042835711738,2579562105734738,2661995093820773,2755067507961351,2860981252822378,2982590854313480,3123664596695610,3289281955406130,3486458226132944]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8659 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab7 FermatRank62Midwindow.lab716) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n8660 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8663 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8653 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab7 FermatRank62Midwindow.lab720) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70368206127103∈X
  · exact n8654 _c _card _cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8659 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8651 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab7 FermatWindowSuccessorSieve.s555) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:50153464778743∈X
  · exact n8652 _c _card _cover (admitChoice h (req 50153464778743 hp) (FermatRank62Midwindow.kill50153464778743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8653 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8664 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s309 FermatRank60Midwindow.lab589) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8650 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s309 FermatWindowSuccessorSieve.s555) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:10427556104353∈X
  · exact n8651 _c _card _cover (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8664 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8665 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s275 FermatWindowSuccessorSieve.s550) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8649 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s275 FermatWindowSuccessorSieve.s555) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6269183097343∈X
  · exact n8650 _c _card _cover (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8665 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8666 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s581) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8648 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s585) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n8649 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8666 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8636 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s703) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n8637 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8648 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8570 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s705) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398180729727∈X
  · exact n8571 _c _card _cover (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8636 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8480 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s706) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398113619967∈X
  · exact n8481 _c _card _cover (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8570 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8478 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatRank56Midwindow.set412) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:39444906847∈X
  · exact n8479 _c _card _cover (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8480 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8667 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set172 FermatWindowSuccessorSieve.s707) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n8667
