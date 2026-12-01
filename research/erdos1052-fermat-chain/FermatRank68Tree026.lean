import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets16
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank68Sets02
import FermatRank68Sets05
import FermatRank68Tree025

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n871 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab22 FermatRank58Midwindow.lab53) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n872 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n875 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n881 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab731 FermatRank60Midwindow.lab731) : False:=by
  exact _c.finish FermatRank60Midwindow.lab731 FermatRank60Midwindow.lab731 h 3000000000000001 40 313965977871297312640085075250529070007311523638701687654871002076406318473059719789444027926106166260419995315103734478576986968031232 156982988935649350229559860533951577451963145964493982939985057527381810111223429714589420847782611598949777469635657596717982341016171 [9049190709548823,9542565032090597,10123565800572095,10817812649461267,11661990989015211,12710549724013644,14047933625916648,15812538423492407,18247986654324833,21826608544621117,27600128767890006]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n882 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab480 FermatRank60Midwindow.lab480) : False:=by
  exact _c.finish FermatRank60Midwindow.lab480 FermatRank60Midwindow.lab480 h 3000000000000001 41 257398226916799192930311032881283720021619346525482215857166442517034087123826945148663583777819188148567324496825942016 128699113458400270863077371405683369314578937896210455310050598223219064274916942188417258585579023458333308406752739221 [7824258469362843,8151985859572583,8527485739465155,8962024904890722,9470715363106695,10074307751439116,10802091765827188,11696792219369691,12823270160353947,14284992453120851,16257776117539828,19066424929510098]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n880 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab480 FermatRank60Midwindow.lab731) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n881 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n882 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n884 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab203 FermatRank60Midwindow.lab1260) : False:=by
  exact _c.finish lab203 FermatRank60Midwindow.lab1260 h 1899534375366751 41 1197666882338592370111864577454449662050870209342438956829237690451219610575170208391610952309787472192883391500616958659142877184 598833441169300685254271494683019822905300336215113782831072882534717919232392256347763608635639279630679342759162955581805389339 [5455797553197060,5723691539855180,6035234632751275,6402040898175327,6840245741877965,7372943317767105,8034391265518454,8877683325502216,9989758447304419,11523482226359468,13774756077971501,17400899876465177]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n885 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab442 lab437) : False:=by
  exact _c.finish FermatRank60Midwindow.lab442 lab437 h 1899534375366751 42 981881330076137116935132188234446648540592896094886155367069146119879179409444074143856080450048019243203551035392 490940665038072650345095940128877032906413738330762047173418046931138387715311339672338963534562788359738401186789 [5039131249946040,5250805894001204,5493086648060771,5773128829048025,6100506687888431,6488329959236832,6955041775551783,7527437964999789,8245999342993603,9174906804713353,10422359688977410,12186122947598800,14870386952375181]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n883 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab442 FermatRank60Midwindow.lab1260) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n884 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n885 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n879 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab442 FermatRank58Midwindow.lab68) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n880 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n883 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n888 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab721 FermatRank60Midwindow.lab721) : False:=by
  exact _c.finish FermatRank60Midwindow.lab721 FermatRank60Midwindow.lab721 h 3000000000000001 41 584807205705525935888448870276155080659895248038138612461967397623520937698073163236387126010109048821814349508106213954420736 292403602852765299279681875080479239757363984573812588132341358569478124472161145744914076111721182153572038258990280430725739 [5142352070657431,5235826943100388,5337830927767193,5449587186254826,5572564507075643,5708542221010022,5859696852704004,6028719501571444,6218977464464961,6434740858347161,6681506932055333,6966474998719508]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n889 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab472 FermatRank60Midwindow.lab472) : False:=by
  exact _c.finish FermatRank60Midwindow.lab472 FermatRank60Midwindow.lab472 h 3000000000000001 42 479441558787225173656476722809083238284325872595388844343212326088983727849697592013820230547001935818357997568 239720779393614694653172614690005246516198125853760838952505416686035556597456518832677342179367484655225143189 [4776617152077948,4846621962716976,4922369932940183,5004598042368389,5094175000557863,5192132055974224,5299702875988984,5418375774579355,5549962990722242,5696693885442981,5861342280101715,6047403476356919,6259345144732191]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n887 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab472 FermatRank60Midwindow.lab721) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n888 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n889 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n890 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank60Midwindow.lab1252) : False:=by
  exact _c.finish FermatRank58Midwindow.lab18 FermatRank60Midwindow.lab1252 h 1219767446077951 43 1828896496586756998552255683083919153624387264428448221398646284118069669994421441375941187981605565628416 914448248293389369770956877625310451950821242335549193238924055172739678209911986870557211001326470652901 [3617247907757154,3794839396668316,4000845583179742,4242679013936101,4530576069899786,4879083199025493,5309592257575944,5854904131553910,6568004948691678,7540416385351147,8945013191307248,11152242733369379,15125274357910183,24395773727054420]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n886 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank60Midwindow.lab1264) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n887 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n890 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n878 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank58Midwindow.lab68) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n879 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n886 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n870 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank58Midwindow.lab75) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n871 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n878 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n893 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab275 FermatRank60Midwindow.lab1191) : False:=by
  exact _c.finish FermatRank60Midwindow.lab275 FermatRank60Midwindow.lab1191 h 1219767446077951 42 914448248293378499276127841541959576812193632214224110699323142059034834997210720687970593990802782814208 457224124146694079417146175481033104052160931275968073080316532114936233714804263891776006263696254531583 [3976043808031966,4207961354623355,4482492295229607,4812569733864972,5216949398608660,5723901985822794,6378123361866107,7254690328925557,8490158520188475,10361691326999828,13530770716275335,20062758411493547,41360881513999022]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n894 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab210 FermatRank60Midwindow.lab1201) : False:=by
  exact _c.finish FermatRank60Midwindow.lab210 FermatRank60Midwindow.lab1201 h 1219767446077951 43 111626983434250305087417949406977487403832230494900404138100969489628275756495449302730785399267917824 55813491717126020329979977870625013440901968179732920445316406594416322612157616099740559979841050493 [2765635069407153,2851684386976320,2947878097207100,3056122455241054,3178833243123109,3319118201040737,3481043885531437,3670036348188059,3893501065941906,4161816139583908,4489990216854688,4900569337063333,5429047912274226,6134722527662436]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n892 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab210 FermatRank60Midwindow.lab1221) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:200613794127871∈X
  · exact n893 _c _card _cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n894 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n897 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab460 FermatRank60Midwindow.lab1245) : False:=by
  exact _c.finish FermatRank60Midwindow.lab460 FermatRank60Midwindow.lab1245 h 1219767446077951 42 239717121600619413314241256893175451303855687523165565275163365751923627785508807164027363391125004698047741952 119858560800311265331083986590236475416243085747154922244283769939665181709127390622054689409742570864987140361 [3229706578768567,3364944963835630,3519695178530683,3698508195128944,3907469599898741,4154905994577477,4452521161123369,4817301447769568,5274875242338854,5865809820908916,6658353068679737,7776898621823505,9474672207273311]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n898 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab271 FermatRank60Midwindow.lab1242) : False:=by
  exact _c.finish FermatRank60Midwindow.lab271 FermatRank60Midwindow.lab1242 h 1219767446077951 43 446507933737001220349671797627909949615328921979601616552403877958513103025981797210923141597071671296 223253966868504306590267751269606753642601467527996489131741192021352586517266625362369615256230621449 [2597089194202041,2668840820298949,2748479109487621,2837379987570383,2937259205591184,3050284156183274,3179232950615967,3327725827224271,3500570407511959,3704291982136178,3947975861782172,4244659344973738,4613742734924823,5085410741409058]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n896 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab271 FermatRank60Midwindow.lab1245) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n897 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n898 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n901 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab459 FermatRank62Midwindow.lab998) : False:=by
  exact _c.finish FermatRank62Midwindow.lab459 FermatRank62Midwindow.lab998 h 1219767446077951 42 1828924403332615561128527537571270897996238222486071946499680809360442077063360565238266870677955382607872 914462201666320235474651548559461416325150471857950852086022547604174015966025020960604389328373335979499 [3083716484035819,3203099791932067,3338822265454074,3494484651719329,3674829600766392,3886233307915682,4137475099551924,4440987352255012,4814976117550647,5287213033169657,5902267573735387,6736469993421699,7932335532657762]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n902 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab314 FermatRank62Midwindow.lab1789) : False:=by
  exact _c.finish FermatRank60Midwindow.lab314 FermatRank62Midwindow.lab1789 h 1219767446077951 43 6976686464640644067963621837936092962739514405931275258631310593101767234780965581420674087454244864 3488343232320380340194615484589895930983279980610524112015405447867073322350973658299120406678497691 [2572603360340886,2642380663104138,2719747442976661,2806013140493609,2902806807588767,3012180959073990,3136758731935476,3279946996367165,3446252685702639,3641765792570576,3874921341046286,4157748350473198,4508012202393354,4953096904873350]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n900 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab314 FermatRank60Midwindow.lab1268) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n901 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n902 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n905 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab462 FermatRank62Midwindow.lab1001) : False:=by
  exact _c.finish FermatRank62Midwindow.lab462 FermatRank62Midwindow.lab1001 h 1219767446077951 42 7671064940595602778503627564945331812549213961526221509491397217423739645595161472221123688752030973093727961088 3835532470297858516909748014554633776032309920352464505294039193549937531717805690017884208776413892442260116459 [2819866411081770,2913070938715473,3017805250726883,3136349821990812,3271628983304652,3427455406124328,3608895145769489,3822828810681108,4078843882815001,4390711042204290,4778945012888187,5275509090756027,5933096349850623]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n906 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab298 FermatRank62Midwindow.lab1792) : False:=by
  exact _c.finish FermatRank62Midwindow.lab298 FermatRank62Midwindow.lab1792 h 1219767446077951 43 29262343945388111976836090929342706457990196230855171542378340545889114719910743062015059007705689050054656 14631171972694319188269431910518068269616341658083820946186656420021182357814213188035648716474568217618331 [2390352393862540,2446247923612063,2507749158763342,2575743903476897,2651317885395499,2735813166440596,2830908536836224,2938732190765322,3062022891190127,3204365849644565,3370547115047850,3567102283546802,3803196342541030,4092093857456229]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n904 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab298 FermatRank62Midwindow.lab1798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n905 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n906 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n908 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab455 FermatRank62Midwindow.lab1288) : False:=by
  exact _c.finish FermatRank62Midwindow.lab455 FermatRank62Midwindow.lab1288 h 828652498124287 43 14288471901036059071316621387275553890595611113172437082028756323128453727057504415923959927171526426624 7144235950518161325686446118792662218970956440796049276871279664442273209163356251755216001155541373931 [2330996891180608,2436157509315729,2557148193337760,2697834275315347,2863451020890402,3061269538520913,3301692946578248,3600146271209536,3980522629420539,4481918702502779,5173015196400830,6186587720074175,7817028438315163,10873808985120956]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n909 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank62Midwindow.lab1802) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n907 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank62Midwindow.lab1805) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n908 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n909 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n903 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank60Midwindow.lab1292) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n904 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n907 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n899 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank60Midwindow.lab1296) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n900 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n903 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n899
