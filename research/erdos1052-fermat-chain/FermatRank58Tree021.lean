import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets09
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatRank58Context
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank58Tree020

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n381 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab21 lab52) : False:=by
  exact c.finish lab21 lab52 h 1219767446077951 32 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238963823923367353001548312730462086595160041990051753325055412246903286665579254004757589 [5429774187730189,6110056686851959]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n382 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab16 lab67) : False:=by
  exact c.finish lab16 lab67 h 281474439839743 33 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120598013576828020982723473027480572397015924040619212499534962880632401476484072868867 [2776103477755658,3839488038091706,6483017347804442]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n380 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab16 lab74) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n381 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n382 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n383 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set370 lab85) : False:=by
  exact c.finish FermatRank56Midwindow.set370 lab85 h 166840907614207 34 101522600896392927561147538364383290044014185168097151268634798661501931953988459951030272 50761300448197557248750252992539960659136669121569838438893223407833466051838612871226493 [1578357973606989,2122508557713728,3349415195616452,8707442661709997]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n379 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set721) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n380 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n383 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n369 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n370 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n379 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n387 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab22 lab53) : False:=by
  exact c.finish lab22 lab53 h 1219767446077951 32 3745580025009678333035019638955866426622745117549461957424427589873806684148575111937927552986328198406995968 1872790012504850204285977639757129271961899609001291036332972254441852820623085077244679559049312680003524867 [5429474315834235,6109664722008008]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n388 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab18 lab68) : False:=by
  exact c.finish lab18 lab68 h 281474439839743 33 1828896496586756998552255683083919153624387264428448221398646284118069669994421441375941187981605565628416 914448248293389369770956877625310451950821242335549193238924055172739678209911986870557211001326470652901 [2776027464092700,3839338095196983,6482576072824403]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n386 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab18 lab75) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n387 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n388 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n389 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set375 lab86) : False:=by
  exact c.finish FermatRank56Midwindow.set375 lab86 h 166840907614207 34 54505363005005031780965795608875726271402456296338087958057114008607556521726293604849016308236288 27252681502503102959568390718039400132293301892323579767212481023988594510722467660724350880737179 [1578334124521517,2122464123033396,3349301086750164,8706646637932414]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n385 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set375 FermatRank56Midwindow.set723) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n386 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n389 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n391 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab15 lab73) : False:=by
  exact c.finish lab15 lab73 h 166840907614207 34 25989785829476589455653769821282122251267631403032870724770508457344494580221045747463749632 12994892914738633870209931570627661314922913937107777698917489896672512955209092944269188123 [1302775415835672,1641432178483352,2267788939089635,3819179488843753]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n392 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set366 lab84) : False:=by
  exact c.finish FermatRank56Midwindow.set366 lab84 h 166840907614207 35 774555976077216549386196429171625442840684396118905267857626332561507659561069182976 387277988038622120786527734502952780414034026658967646549916373958250276094547695717 [978956963590397,1142526717674082,1388604272273860,1800672719725096,2632159399342828]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n390 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank56Midwindow.set719) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n391 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n392 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n384 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank56Midwindow.set723) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n385 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n390 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n368 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n369 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n384 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n368
