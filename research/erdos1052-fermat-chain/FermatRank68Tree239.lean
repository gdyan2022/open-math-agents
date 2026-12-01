import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets05
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets13
import BinaryChildSieveSets14
import BinaryChildSieveSets15
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Sets00
import FermatRank60Sets07
import FermatRank60Sets09
import FermatRank62Sets00
import FermatRank62Sets08
import FermatRank62Sets09
import FermatRank64NineGate
import FermatRank68Tree238

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7683 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab5 FermatWindowSuccessorSieve.s552) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7684 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s281 FermatRank60Midwindow.lab587) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7682 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s281 FermatWindowSuccessorSieve.s552) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:10427556104353∈X
  · exact n7683 _c _card _cover (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7684 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7680 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s281 FermatWindowSuccessorSieve.s557) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6269183097343∈X
  · exact n7681 _c _card _cover (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7682 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7687 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s339 FermatWindowSuccessorSieve.s554) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7688 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s304 FermatWindowSuccessorSieve.s560) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7686 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s304 FermatWindowSuccessorSieve.s562) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n7687 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7688 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7689 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s214 FermatWindowSuccessorSieve.s579) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7685 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s214 FermatWindowSuccessorSieve.s583) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6269183097343∈X
  · exact n7686 _c _card _cover (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7689 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7679 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s214 FermatWindowSuccessorSieve.s587) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n7680 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7685 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7627 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s214 FermatWindowSuccessorSieve.s705) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n7628 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7679 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7693 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s312 FermatWindowSuccessorSieve.s633) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7695 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab6 FermatWindowSuccessorSieve.s631) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7696 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s287 FermatRank60Midwindow.lab740) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7694 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s287 FermatWindowSuccessorSieve.s631) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:10427556104353∈X
  · exact n7695 _c _card _cover (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7696 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7692 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s287 FermatWindowSuccessorSieve.s633) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6269183097343∈X
  · exact n7693 _c _card _cover (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7694 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7699 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s340 FermatWindowSuccessorSieve.s632) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7700 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s306 FermatWindowSuccessorSieve.s653) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7698 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s306 FermatWindowSuccessorSieve.s654) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n7699 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7700 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7701 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s697) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7697 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s700) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6269183097343∈X
  · exact n7698 _c _card _cover (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7701 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7691 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s703) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n7692 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7697 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7706 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab5 FermatWindowSuccessorSieve.s555) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7709 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab29 FermatRank62Midwindow.lab720) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7711 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab711 FermatRank62Midwindow.lab711) : False:=by
  exact _c.finish FermatRank62Midwindow.lab711 FermatRank62Midwindow.lab711 h 3000000000000001 38 7739504630442920932503517262352391685673026964963941780949560797930647975108774616683805441033766961152 3869752315221473669343560775917972674888141994943894592423669156284634664007206144903388885639488290027 [11137587330456094,12018697224731425,13113782743576052,14511561614416274,16357661940890295,18908971530301225,22664976359938907,28742648421577044,40257469291818270]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7712 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab12 FermatRank62Midwindow.lab12) : False:=by
  exact _c.finish FermatRank62Midwindow.lab12 FermatRank62Midwindow.lab12 h 3000000000000001 39 6345065738004874060308838017311044997791813821940673689615455930505087405336477592190976 3172532869002450455356676866479075025641593994155593080966063526202886583739967210777877 [9216157754247361,9747676108898416,10378589250614074,11139653387071599,12075773487748360,13255196647646395,14786944345425607,16856610250357884,19807905097852741,24356612024701671]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7710 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab12 FermatRank62Midwindow.lab711) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7711 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7712 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7708 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab12 FermatRank62Midwindow.lab720) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n7709 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7710 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7715 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab716 FermatRank62Midwindow.lab716) : False:=by
  exact _c.finish FermatRank62Midwindow.lab716 FermatRank62Midwindow.lab716 h 3000000000000001 38 4155178311396046513385332824660284980461184353917680455664364470386531339015813218743144916492533639848088567808 2077589155698030345833010972384080144373857458022296869212649293562220979572183265324643265119010643092497640381 [11136524892909934,12017426611594205,13112228037952784,14509603455919712,16355100751303177,18905445491590685,22659752318144823,28733976666250616,40239892960740924]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7716 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab22 FermatRank62Midwindow.lab22) : False:=by
  exact _c.finish FermatRank62Midwindow.lab22 FermatRank62Midwindow.lab22 h 3000000000000001 39 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120584974830691827637981482674894377748712419377651936252210516437562970800762618468931 [9215448914632159,9746862288603838,10377641745709878,11138531515075883,12074417488983246,13253514808263697,14784787962963545,16853720487223824,19803786292428292,24350177093028692]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7714 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab22 FermatRank62Midwindow.lab716) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7715 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7716 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7717 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab7 FermatRank62Midwindow.lab701) : False:=by
  exact _c.finish FermatRank60Midwindow.lab7 FermatRank62Midwindow.lab701 h 1219767446077951 40 48409009841956131441565231455314979536375532699132337109492919391670893900577374208 24204504920978512116280232153734599882985745652028597815322336518722526702704698813 [2168884323450475,2213038005194044,2261500254669272,2314934072663180,2374145844358488,2440126316235563,2514106477497397,2597635078934988,2692688237950473,2801827772233875,2928435559402135]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n7717
