import BinaryChildSieveSets30
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets20
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets02
import FermatRank60Clash01
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets06
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Sets16
import FermatRank60Sets17
import FermatRank60Tree003
import FermatRank60Tree004

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n210 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab745 lab745) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n211 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab493 lab493) : False:=by
  exact c.finish lab493 lab493 h 3000000000000001 32 17019610363478206518826323249808527279969011113646819146401236870703232364608770943971921577953417788817770773741568 8509805181739107922253979107877878665634247481216240113124198602136958955188036005725097977967673659257269060512441 [58400828266457502,144452039190407434]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n209 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab493 lab745) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n210 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n211 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n207 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab493 lab768) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n208 c (admitChoice h (req 828648012613111 hp) (kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n209 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n213 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab517 lab757) : False:=by
  exact c.finish lab517 lab757 h 1219767446077951 32 1641848836269663343846045177907732122677005562174475952341231168520303838701101703471267329027108929340284512111974940672 820924418134832477093273009755651854574621392952490621493320086075921446292361028848042249804979384276801615344590651903 [32626120210707623,192569513165796330]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n214 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab359 lab652) : False:=by
  exact c.finish lab359 lab652 h 1219767446077951 33 132965705964673488428330650389129119374757899325365774581259663052369002848506022999780637327761076475138834169856 66482852982336889651671875520389848734003729901195860357569738973854207272528502328185543721314172622781638036423 [15085064372015681,23395817527399269,56575802383095104]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n212 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab359 lab757) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n213 c (admitChoice h (req 828648012613111 hp) (kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n214 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n206 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab359 lab768) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n207 c (admitChoice h (req 609883723038847 hp) (kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n212 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n216 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab483 lab770) : False:=by
  exact c.finish lab483 lab770 h 609883723038847 33 2127451295434775814853290406226065909996126389205852393300154608837904045576096367996490197244177223602221346717696 1063725647717391767149804463737793886977699456493677573280079942632981629427756929440440753520496795577477840704983 [9094679832270226,16089795888706675,88779083725466357]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n218 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab489 lab1359) : False:=by
  exact c.finish lab489 lab1359 h 828648012613111 33 531862823858693953713322601556516477499031597301463098325038652209476011394024091999122549311044305900555336679424 265931411929348242571068263470024402687038025695206943661578922812382864987502664643833930646717748321858343435871 [6933425538488925,9007063872674075,13214082244872138]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n219 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab3 lab1358) : False:=by
  exact c.finish FermatRank58Midwindow.lab3 lab1358 h 828648012613111 34 4155178311396046513385332824660284980461184353917680455664364470386531339015813218743144916492533639848088567808 2077589155698036551619679050251847703006849063869041482477991765366055485426952019126568244344084491311397799713 [5313156757204156,6355413330456139,8028825734493405,11155678369220607,19083133553514474]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n217 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab3 lab1359) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n218 c (admitChoice h (req 609883723038847 hp) (kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n219 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n215 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab3 lab1361) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:360917808476671∈X
  · exact n216 c (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n217 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n205 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab3 lab1363) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n206 c (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n215 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n197 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab3 lab1365) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n198 c (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n205 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n195 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab3 FermatWindowSuccessorSieve.s1213) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n196 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n197 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n222 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab231 lab765) : False:=by
  exact c.finish lab231 lab765 h 609883723038847 33 3962626370786775517441800838324424543064589806061538191846175128540491763255692603742108385809288684109824 1981313185393398485964785930160069360101329122235644871131628916663333560759534358760848236220441233460161 [6095073050990634,8477826643676013,14520617167290814]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n224 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab360 lab769) : False:=by
  exact c.finish lab360 lab769 h 609883723038847 33 63402021932588408279068813413190792689033436896984611069538802056647868212091081659873734172948618945757184 31701010966294417931872524341151955249992696423216316133183693311523866752157239095394354975934411408110151 [4893221951256755,6269143040174977,8947360120500836]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n226 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab484 lab771) : False:=by
  exact c.finish lab484 lab771 h 609883723038847 33 1014432350921414532465101014611052683024534990351753777112620832906365891393457306557979746767177903132114944 507216175460711417758114130579162726829728756240289309552271026852980388580111427029123064658808921305846871 [4031803136867872,4889029249859097,6319295896433034]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n227 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab75 lab904) : False:=by
  exact c.finish lab75 lab904 h 609883723038847 34 1981313185393387758720900419162212271532294903030769095923087564270245881627846301871054192904644342054912 990656592696704732634839178644129171737144549740383215681745804817631614358390397761984554623095469726881 [3103425099610643,3542300221050735,4168662114844239,5135284140621534,6822818031873598]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n225 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab75 lab905) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:360917808476671∈X
  · exact n226 c (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n227 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n223 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab75 lab906) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n224 c (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n225 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n221 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab75 lab907) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n222 c (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n223 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n229 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab228 lab762) : False:=by
  exact c.finish lab228 lab762 h 609883723038847 34 118095468604170546455436969945562617274063521804259365554039929167642943956127542368832480484524032 59047734302086162983690959965536878083263765400787660563629926642962491041202398512932143697590719 [2256374813294501,2457411989311470,2714370624660699,3054353277313978]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n231 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab357 lab766) : False:=by
  exact c.finish lab357 lab766 h 609883723038847 34 1889527497666728743286991519129001876385016348868149848864638866682287103298040677901319687752384512 944763748833379864098750241453978563994408881717978901854334400848560286002851913516859739985359929 [2073394238207800,2235988183248113,2439225458646126,2700522109581271]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n232 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set340 lab1360) : False:=by
  exact c.finish FermatRank56Midwindow.set340 lab1360 h 360917808476671 35 59047734302085273227718484972781308637031760902129682777019964583821471978063771184416240242262016 29523867151043245096237478441186472938470518135546667310199105396465798138238794714952770280421599 [1698217380234158,1905922238195446,2190010789341233,2602111535850044,3253912996527323,4440315201203658]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n230 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set340 lab1362) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n231 c (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n232 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n228 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set340 lab1364) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n229 c (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n230 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n220 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set340 FermatRank58Midwindow.lab102) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n221 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n228 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n194 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set340 FermatWindowSuccessorSieve.s1213) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n195 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n220 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n168 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set340 FermatWindowSuccessorSieve.s1214) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n169 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n194 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n158 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set800) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61299643920583∈X
  · exact n159 c (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n168 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n158
