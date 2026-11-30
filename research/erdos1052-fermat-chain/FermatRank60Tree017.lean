import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Context
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank60Tree016

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n580 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank58Midwindow.lab75) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n581 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n582 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n591 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab275 lab1191) : False:=by
  exact c.finish lab275 lab1191 h 1219767446077951 34 914448248293378499276127841541959576812193632214224110699323142059034834997210720687970593990802782814208 457224124146694079417146175481033104052160931275968073080316532114936233714804263891776006263696254531583 [3218702130311591,3386895724452944,3585993836183686,3825375942302927,4118644262059469]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n592 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab210 lab1201) : False:=by
  exact c.finish lab210 lab1201 h 1219767446077951 35 111626983434250305087417949406977487403832230494900404138100969489628275756495449302730785399267917824 55813491717126020329979977870625013440901968179732920445316406594416322612157616099740559979841050493 [2251098312308148,2308506408504640,2372682370922788,2444897964192843,2526764885559394,2620356474505845]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n590 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab210 lab1221) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n591 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n592 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n595 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab460 lab1245) : False:=by
  exact c.finish lab460 lab1245 h 1219767446077951 34 239717121600619413314241256893175451303855687523165565275163365751923627785508807164027363391125004698047741952 119858560800311265331083986590236475416243085747154922244283769939665181709127390622054689409742570864987140361 [2614524373288840,2708370336745751,2815756142824547,2939839847410186,3084844420972690]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n596 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab271 lab1242) : False:=by
  exact c.finish lab271 lab1242 h 1219767446077951 35 446507933737001220349671797627909949615328921979601616552403877958513103025981797210923141597071671296 223253966868504306590267751269606753642601467527996489131741192021352586517266625362369615256230621449 [2113909809234219,2160490187861054,2212190502758329,2269903990056307,2334744496751966,2408119070671006]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n594 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab271 lab1245) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n595 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n596 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n598 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab314 lab1268) : False:=by
  exact c.finish lab314 lab1268 h 323137607512171 35 6976686464640644067963621837936092962739514405931275258631310593101767234780965581420674087454244864 3488343232320380340194615484589895930983279980610524112015405447867073322350973658299120406678497691 [2093979479347233,2496341915648044,3135310801329255,4306507311132813,7149514612569461,24168174321595928]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n599 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set375 lab1292) : False:=by
  exact c.finish FermatRank56Midwindow.set375 lab1292 h 281474439839743 36 54505363005005031780965795608875726271402456296338087958057114008607556521726293604849016308236288 27252681502503102959568390718039400132293301892323579767212481023988594510722467660724350880737179 [1671177308316900,1945635669422998,2355180805641064,3032102104952962,4365133576768029,8205187730007201,133110219097580686]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n597 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set375 lab1296) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n598 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n599 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n593 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set375 lab1303) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n594 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n597 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n589 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set375 FermatRank58Midwindow.lab86) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n590 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n593 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n579 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set375 FermatRank56Midwindow.set723) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n580 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n589 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n602 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab218 lab1207) : False:=by
  exact c.finish lab218 lab1207 h 1219767446077951 35 53227081378768055205178920593985786370596109113411319244330001320641524900292701690805759246336 26613540689384562651709528828598342638016172925385243529754679296640945054505292118533888255741 [1740912916573252,1763067932074494,1787190298682145,1813554241153737,1842487432369334,1874384682053169]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n603 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab15 lab1276) : False:=by
  exact c.finish FermatRank58Midwindow.lab15 lab1276 h 281474439839743 36 25989785829476589455653769821282122251267631403032870724770508457344494580221045747463749632 12994892914738633870209931570627661314922913937107777698917489896672512955209092944269188123 [1379409263826006,1552422567799787,1790162667948708,2137310271131766,2691960661233589,3719467641182761,6273780754160241]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n601 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab15 FermatRank58Midwindow.lab73) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n602 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n603 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n605 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab197 lab1217) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n606 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set366 lab1299) : False:=by
  exact c.finish FermatRank56Midwindow.set366 lab1299 h 200613794127871 37 774555976077216549386196429171625442840684396118905267857626332561507659561069182976 387277988038622120786527734502952780414034026658967646549916373958250276094547695717 [1034897361509848,1170060657581014,1357487111665230,1634754381333613,2086820673850036,2955075301474442,5304472284916956,34907138118516167]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n604 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank58Midwindow.lab84) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n605 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n606 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n600 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank56Midwindow.set719) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n601 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n604 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n578 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank56Midwindow.set723) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n579 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n600 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n516 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set366 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n517 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n578 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n611 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab214 lab1206) : False:=by
  exact c.finish lab214 lab1206 h 1219767446077951 34 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238969525293506028723294979363574598571158257466934451426416191826868143078694141515589359 [4516554440496474,4919474231474218,5434592922089461,6116356250895760]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n614 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab478 lab729) : False:=by
  exact c.finish lab478 lab729 h 1219767446077951 33 479434243201238826628482513786350902607711375046331130550326731503847255571017614328054726782250009396095483904 239717121600621061182215669562352643778724294162551314673053419444790495016121913419463987875877722200803799817 [4800545392988781,5285420536564684,5922176355854628]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n615 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab436 lab1258) : False:=by
  exact c.finish lab436 lab1258 h 1219767446077951 34 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133366659384928530464473064791875011602619407350670286797625441280373520626960036293223657740953 [3410615286269586,3606932916318833,3841896851821034,4128164580295751,4484598460442523]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n613 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab436 lab1275) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n614 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n615 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n617 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab470 lab719) : False:=by
  exact c.finish lab470 lab719 h 1219767446077951 34 893015867474002440699343595255819899230657843959203233104807755917026206051963594421846283194143342592 446507933737005876060830452057095082253756009285751551352576967505684712764953097107231492474392703753 [3260784277572283,3434955636468059,3641626377562167,3890828783232412]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n618 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab9 lab1250) : False:=by
  exact c.finish FermatRank58Midwindow.lab9 lab1250 h 1219767446077951 35 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120600797448966046254168376336736066318131170281769170977343917145298863153972902337177 [2588451798460030,2676792754458437,2777324384503753,2892757091938492,3026669081059745,3183883885021936]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n616 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab9 lab1262) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n617 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n618 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n612 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab9 lab1275) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n613 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n616 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n610 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab9 FermatRank58Midwindow.lab72) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n611 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n612 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n622 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab227 lab1214) : False:=by
  exact c.finish lab227 lab1214 h 1219767446077951 33 1445293338379357083099136981863105786720927861933525849006441198555230437336450616213194719927068075260609470398464 722646669189681744525516426712831983308512418906495936135755107403894427895816941003130860714434113450446495076739 [7445369703331168,8858238072063196,11100654499591750]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n622
