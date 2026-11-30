import BinaryChildSieveClash01
import BinaryRank56Clash11
import BinaryRank56Sets09
import BinaryRank56Sets18
import FermatRank58Context
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n396 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab9 lab72) : False:=by
  exact c.finish lab9 lab72 h 166840907614207 33 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120600797448966046254168376336736066318131170281769170977343917145298863153972902337177 [2440540267119457,4250874767526093,20206912978559581]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n398 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab19 lab78) : False:=by
  exact c.finish lab19 lab78 h 152470918411831 33 57152143445834846468941508444937461687638206166737292787653197275948039796581703647373659962865681956864 28576071722917908588949845141013262045511282608380747674987647316838726900579326792300435589713916593877 [1942931213126071,3069244413037959,8015739720870731]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n399 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set376 lab89) : False:=by
  exact c.finish FermatRank56Midwindow.set376 lab89 h 152470918411831 34 1703266604120577766565725459007545163859075491629162215818560042260528796809366454105784295882752 851633302060311569819755623042995182708208130958961541147258618571841541198653328419921285082283 [1276331085998444,1643407616526545,2366583757739365,4452121449094450]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n397 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set376 lab93) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n398 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n399 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n395 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank56Midwindow.set729) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n396 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n397 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n401 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab7 lab70) : False:=by
  exact c.finish lab7 lab70 h 166840907614207 34 48409009841956131441565231455314979536375532699132337109492919391670893900577374208 24204504920978736965778810108332491560357736882554018256901571678006331601662272871 [1226010133377537,1518044009272100,2032421399083974,3179150532883294]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n402 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set368 lab91) : False:=by
  exact c.finish FermatRank56Midwindow.set368 lab91 h 103581759832063 35 24204504920978065720782615727657489768187766349566168554746459695835446950288687104 12102252460489527231279025462520925658386034457167365892536126051620634545236218709 [856803761387939,1089908317291625,1531956966254602,2692046913604124,13884806494697695]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n400 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank56Midwindow.set727) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n401 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n402 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n394 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank56Midwindow.set729) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n395 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n400 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n405 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab8 lab71) : False:=by
  exact c.finish lab8 lab71 h 166840907614207 34 25989785829476589455653769821282122251267631403032870724770508457344494580221045747463749632 12994892914738655109468797120180627686855616694896923744579519427088322251635378235628060513 [1225995743725328,1518021279531779,2032379383079232,3179044414118543]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n407 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab17 lab77) : False:=by
  exact c.finish lab17 lab77 h 152470918411831 34 436036250654867908240825717505931561947923325857065527249551370818695371983197812251080779745984512 218018125327440755328815353335025151615862270676689714879529529985466487454807113744288698528402813 [1089896945139065,1339449764804960,1770072610644000,2691036077097333]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n408 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set372 lab88) : False:=by
  exact c.finish FermatRank56Midwindow.set372 lab88 h 152470918411831 35 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369412783427579407827916232279471144794538455544932182025046271626571080498676227 [856796934269832,991508268393721,1189936863056585,1511291992372482,2121063710090876,3723617931740814]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n406 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set372 lab92) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n407 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n408 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n404 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set372 FermatRank56Midwindow.set728) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n405 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n406 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n410 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab6 lab69) : False:=by
  exact c.finish lab6 lab69 h 166840907614207 35 369331434951447536022683955805320583621029149621065804363196711667410994724864 184665717475731513481992641577619274760586667478606213011443932614387429539999 [834461894332630,945772109479300,1101625643321715,1335448025215624,1725264251792044]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n412 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab10 lab76) : False:=by
  exact c.finish lab10 lab76 h 152470918411831 35 6196353259770384824520349626280317380656068185488939150015093682133874419273903898624 3098176629885333088836085611539949022715650427610810045831846249844300074337569632899 [770819031838996,875214490369123,1022020126793553,1243666795754041,1616963575254818]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n412
