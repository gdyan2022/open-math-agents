import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Sets02
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets01
import FermatRank62Sets22
import FermatRank62Tree022

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n785 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set375 lab1802) : False:=by
  exact c.finish FermatRank56Midwindow.set375 lab1802 h 828652498124287 38 54505363005005031780965795608875726271402456296338087958057114008607556521726293604849016308236288 27252681502503102959568390718039400132293301892323579767212481023988594510722467660724350880737179 [1764020492112283,1819530023818888,1882043655030991,1952976299758266,2034151494223025,2127960386611751,2237601224003552,2367451267345714,2523665240205055]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n783 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set375 lab1805) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n784 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n785 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n779 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set375 FermatRank60Midwindow.lab1292) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n780 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n783 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n775 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set375 FermatRank60Midwindow.lab1296) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n776 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n779 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n771 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set375 FermatRank60Midwindow.lab1303) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n772 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n775 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n767 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set375 FermatRank58Midwindow.lab86) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n768 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n771 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n757 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set375 FermatRank56Midwindow.set723) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n758 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n767 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n788 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab218 FermatRank60Midwindow.lab1207) : False:=by
  exact c.finish FermatRank60Midwindow.lab218 FermatRank60Midwindow.lab1207 h 1219767446077951 37 53227081378768055205178920593985786370596109113411319244330001320641524900292701690805759246336 26613540689384562651709528828598342638016172925385243529754679296640945054505292118533888255741 [1840393654663152,1866777810431817,1895504862238639,1926901381225846,1961357589296388,1999343660856714,2041431305135873,2088322738576860]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n789 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab15 FermatRank60Midwindow.lab1276) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n787 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab15 FermatRank58Midwindow.lab73) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n788 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n789 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n791 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab197 FermatRank60Midwindow.lab1217) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n793 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab134 lab1782) : False:=by
  exact c.finish lab134 lab1782 h 281474439839743 38 6345162556024557972571721147773955627750886573006071954289674916343870747124278746939392 3172581278012376599110690159718840689229073861465677130782507563854216846288577672711927 [1235064027446626,1359548605460741,1521414238911886,1740473147414707,2053542641947180,2537674200857249,3385772989942285,5255491066826536,12788421486466952]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n794 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set366 lab1808) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n792 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank60Midwindow.lab1299) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n793 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n794 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n790 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank58Midwindow.lab84) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n791 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n792 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n786 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank56Midwindow.set719) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n787 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n790 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n756 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank56Midwindow.set723) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n757 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n786 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n662 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n663 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n756 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n799 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab214 FermatRank60Midwindow.lab1206) : False:=by
  exact c.finish FermatRank60Midwindow.lab214 FermatRank60Midwindow.lab1206 h 1219767446077951 36 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238969525293506028723294979363574598571158257466934451426416191826868143078694141515589359 [4782234113466855,5217624184896898,5774254979720052,6510959879985809,7531983801104569,9041274095962205,11499134977005928]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n802 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab478 FermatRank60Midwindow.lab729) : False:=by
  exact c.finish FermatRank60Midwindow.lab478 FermatRank60Midwindow.lab729 h 1219767446077951 35 479434243201238826628482513786350902607711375046331130550326731503847255571017614328054726782250009396095483904 239717121600621061182215669562352643778724294162551314673053419444790495016121913419463987875877722200803799817 [5091487538018405,5615759320099976,6304252249780733,7248455307144139,8623314763349310,10810511228947605]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n803 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab436 FermatRank60Midwindow.lab1258) : False:=by
  exact c.finish FermatRank60Midwindow.lab436 FermatRank60Midwindow.lab1258 h 1219767446077951 36 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133366659384928530464473064791875011602619407350670286797625441280373520626960036293223657740953 [3611239714873680,3825534911247247,4082015405059849,4394497779024509,4783571691138691,5281329867367972,5940705446885347]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n801 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab436 FermatRank60Midwindow.lab1275) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n802 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n803 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n805 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab470 FermatRank60Midwindow.lab719) : False:=by
  exact c.finish FermatRank60Midwindow.lab470 FermatRank60Midwindow.lab719 h 1219767446077951 36 893015867474002440699343595255819899230657843959203233104807755917026206051963594421846283194143342592 446507933737005876060830452057095082253756009285751551352576967505684712764953097107231492474392703753 [3452595117429476,3643134765950972,3869228026159802,4141849995053858,4477011117909679,4899019082837899,5446653796913799]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n806 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab9 FermatRank60Midwindow.lab1250) : False:=by
  exact c.finish FermatRank58Midwindow.lab9 FermatRank60Midwindow.lab1250 h 1219767446077951 37 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120600797448966046254168376336736066318131170281769170977343917145298863153972902337177 [2736363329800603,2834251151779521,2945647074473677,3073554410184648,3221938054031341,3396142810690065,3603550919830490,3854655158114416]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n804 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab9 FermatRank60Midwindow.lab1262) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n805 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n806 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n800 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab9 FermatRank60Midwindow.lab1275) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n801 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n804 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n798 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab9 FermatRank58Midwindow.lab72) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n799 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n800 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n810 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab227 FermatRank60Midwindow.lab1214) : False:=by
  exact c.finish FermatRank60Midwindow.lab227 FermatRank60Midwindow.lab1214 h 1219767446077951 35 1445293338379357083099136981863105786720927861933525849006441198555230437336450616213194719927068075260609470398464 722646669189681744525516426712831983308512418906495936135755107403894427895816941003130860714434113450446495076739 [7896604230805785,9411877951567145,11816825757629927,16220602437281994,26887052186525496,90051442890216815]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n813 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab481 FermatRank60Midwindow.lab732) : False:=by
  exact c.finish FermatRank60Midwindow.lab481 FermatRank60Midwindow.lab732 h 1219767446077951 34 99321317443363589487400730367478846135289196616128904368053432436354331098972384431716845339132832459893834107064560037920768 49660658721681982393528476690868597115845564868613367105656446393339873055490963711829615798987275764452353497302172432468757 [8997942676152373,11153120680447087,14960368584012182,23499868323442591,60080757842626086]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n814 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab452 FermatRank60Midwindow.lab1261) : False:=by
  exact c.finish FermatRank60Midwindow.lab452 FermatRank60Midwindow.lab1261 h 1219767446077951 35 378874976896118183191940164973522003354170913438702200161944521554062327765126510336591716660561333521117209008134946816 189437488448060393656348853586753826380572012258769420088680646129143509672266367347828605052472564145825482311398893413 [5092169459867814,5616613322738507,6305361130225249,7249967080333062,8625523546736504,10814098551417133]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n812 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab452 FermatRank60Midwindow.lab1282) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n813 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n814 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n816 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab473 FermatRank60Midwindow.lab722) : False:=by
  exact c.finish FermatRank60Midwindow.lab473 FermatRank60Midwindow.lab722 h 1219767446077951 35 185000370151109228818492461680395242078768455639721647590498314120535424163513601630398715546602071188192505588875264 92500185075555292561587933095693596797605823144242201172334240165820208580566107736389124731588963498169437982952213 [4774010614661964,5221504199207896,5797910979229009,6568310617551459,7650451601468832,9281546508431352]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n816
