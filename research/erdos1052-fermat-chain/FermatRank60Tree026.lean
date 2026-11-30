import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank58Sets00
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Context
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank60Tree025

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n875 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1354) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n876 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n879 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n871 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1423) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n872 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n875 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n869 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1426) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n870 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n871 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n867 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1430) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n868 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n869 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n865 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1443) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n866 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n867 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n863 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1445) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n864 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n865 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n861 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1447) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n862 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n863 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n859 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1448) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n860 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n861 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n857 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatWindowSuccessorSieve.s1231) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n858 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n859 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n887 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab267 lab648) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n889 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab345 lab1097) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n891 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab392 lab658) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n893 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab504 lab1064) : False:=by
  exact c.finish lab504 lab1064 h 3472472556852418 32 1828812778904055227714184040904152542550787389176964914697977888496890858122275781627827287285732875436032 914406389452027877187147040636542145274486909518258156507948538427801247477677306595744367965519742811343 [111119121819277377,395649109520495706612728305392330]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n895 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab551 lab890) : False:=by
  exact c.finish lab551 lab890 h 1529717417287267 32 117044017849859534573707778617865762723250392907325754540670584863801014919825650024180946386286904027906048 58522008924929805543598738766234413491441368672724163908262791591674029457811704874980816747494642062430999 [48950957353192567,272415332062339125730658804956575]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n896 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab215 lab614) : False:=by
  exact c.finish lab215 lab614 h 1219767446077951 33 14287599835187931466517062819563691738678026477945038396077952253881959829080279543967400681919788089344 7143799917593977687237535511954222171612108519525844015576877852136640024896297757484558127190676724049 [19721081758609579,37492334824187937,920444247290114181]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n894 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab215 lab890) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n895 c (admitChoice h (req 980756872896511 hp) (kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n896 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n892 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab215 lab1090) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n893 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n894 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n890 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab215 lab1093) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n891 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n892 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n888 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab215 lab1097) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n889 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n890 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n886 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab215 lab1098) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n887 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n888 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n899 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab349 lab710) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n901 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab455 lab705) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n902 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab255 lab617) : False:=by
  exact c.finish lab255 lab617 h 1219767446077951 33 223243747424811429164329106555682683416844163717891224938718003966905622329379367874490635654996688896 111621873712405951850333023518961287121984498838635765891245862585855772560942279815451969112445749017 [15524719798102182,24505790496441471,63787922012967800]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n900 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab255 lab705) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n901 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n902 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n898 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab255 lab710) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n899 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n900 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n905 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab397 lab717) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n907 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab462 lab1102) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n908 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab341 lab1091) : False:=by
  exact c.finish lab341 lab1091 h 721835618979967 33 223243747424811429164329106555682683416844163717891224938718003966905622329379367874490635654996688896 111621873712406031584551737178840567635022513243025731121387180316258204437733253525919216978055776263 [11619855185420089,21999030075866682,447636475469696267]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n906 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab341 lab1102) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n907 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n908 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n904 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab341 lab1110) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n905 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n906 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n911 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab465 lab712) : False:=by
  exact c.finish lab465 lab712 h 27856672635286014 32 1917649188452098614455628244875112656457734437393625162394346862408515828446423449996180625592924635593212690432 958824594226049341647739530596581690270790032278565166759115568322433346150110221149620558473359152772145466553 [891413524329152479,975334249715828933612886057951526503]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n912 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab380 lab653) : False:=by
  exact c.finish lab380 lab653 h 1219767446077951 33 3571899958796982866629265704890922934669506619486259599019488063470489957270069885991850170479947022336 1785949979398497842407763504240850361212647407665460960486785944449501229499369662310196256943142587577 [9195739259628559,11557394724622917,15905905289712229]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n912
