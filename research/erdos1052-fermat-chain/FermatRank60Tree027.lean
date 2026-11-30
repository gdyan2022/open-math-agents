import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets13
import FermatRank60Sets17
import FermatRank60Tree026

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n910 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab380 lab712) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n911 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n912 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n914 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab438 lab1101) : False:=by
  exact c.finish lab438 lab1101 h 721835618979967 33 3745408571195505106358648915771704407144012573034424145301458715641632477434420800773790284361180928892993536 1872704285597760258139492534107710503586867684517373052938309227831986797479673382313829754490909778832614183 [8020708748213574,11725938466436150,23071729973696882]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n915 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab12 lab1089) : False:=by
  exact c.finish FermatRank58Midwindow.lab12 lab1089 h 721835618979967 34 6976367107025357161385284579865083856776380116184100779334937623965800697793105246077832364218646528 3488183553512705324840386002624874061093087315925221699682911116399887495543546650155847244981822247 [4434549268720419,5253344015936442,6535472298507398,8829395369684811]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n913 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab12 lab1101) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n914 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n915 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n909 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab12 lab1103) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n910 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n913 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n903 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab12 lab1110) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n904 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n909 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n897 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab12 lab1111) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n898 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n903 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n885 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab12 FermatRank58Midwindow.lab46) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n886 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n897 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n919 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab351 lab646) : False:=by
  exact c.finish lab351 lab646 h 1219767446077951 32 436022944189084822586580286241567741048523757261506298708433601497862543612069077879864522763665408 218011472094542620369393736535325451955406291835139614871861041604296528112695925469961896454899249 [33367596712975594,222723833384037107]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n920 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab264 lab619) : False:=by
  exact c.finish lab264 lab619 h 1219767446077951 33 13625717005908900705830633945048991907766367414422071834638550046808204487877158683745766336364544 6812858502954489772916882813124301584580325216048638991742805202155766245065136108711607915070481 [5703305978362001,6443442523658838,7476255146805826]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n918 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab264 lab646) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n919 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n920 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n923 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab399 lab663) : False:=by
  exact c.finish lab399 lab663 h 1219767446077951 32 6976367107025357161385284579865083856776380116184100779334937623965800697793105246077832364218646528 3488183553512687029040055893812124416400195145295082860375241120362093734598694177960710675881167569 [13212273152104021,19348853767504791]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n924 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab343 lab1410) : False:=by
  exact c.finish lab343 lab1410 h 721835618979967 33 13625717005908900705830633945048991907766367414422071834638550046808204487877158683745766336364544 6812858502954494639507380473046856862255745444720970585590815605077953854892326485277244418476559 [5076577811070514,6256005382448953,8311597720023496]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n922 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab343 lab1412) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n923 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n924 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n926 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab389 lab655) : False:=by
  exact c.finish lab389 lab655 h 1219767446077951 33 218011472094542411293290143120783870524261878630753149354216800748931271806034538939932261381832704 109005736047271995839475003424724779127445085088991502815554967617315656119361704776524540156048561 [4552293001532485,4977240308525645,5526401100618508]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n927 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab194 lab1409) : False:=by
  exact c.finish lab194 lab1409 h 721835618979967 34 425803656434653147057207310782780997117698981700689744832454688962756390246161208867055198011392 212901828217328985183772156863264860568141947100651558265814216729289507428730604418819880141871 [3001532828545743,3319188680122287,3739701935422707,4322681346853498]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n925 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab194 lab1411) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n926 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n927 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n921 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab194 lab1412) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n922 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n925 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n917 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab194 lab1413) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n918 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n921 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n931 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab355 lab650) : False:=by
  exact c.finish lab355 lab650 h 1219767446077951 32 27251434011817801411661267890097983815532734828844143669277100093616408975754317367491532672729088 13625717005908929669120633464314974356355201916514822686376948061004890306087761951046506223221063 [15054330643940066,23740130608142226]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n932 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab326 lab634) : False:=by
  exact c.finish lab326 lab634 h 1219767446077951 33 851607312869306294114414621565561994235397963401379489664909377925512780492322417734110396022784 425803656434656107558352829911952143057596506798239627871745747173406753082667787505753196473447 [4746331776838306,5217752021337788,5834656105976504]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n930 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab326 lab650) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n931 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n932 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n935 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab464 lab709) : False:=by
  exact c.finish lab464 lab709 h 1219767446077951 32 114300798681503451732136502556509533909424211823560307168623618031055678632642236351739205455358304714752 57150399340751920179006198132069208953210705509873633623349240859166730200913975886461436229199818272583 [9411688167692965,12014576031834370]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n936 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab347 lab791) : False:=by
  exact c.finish lab347 lab791 h 828652498124287 33 212901828217326573528603655391390498558849490850344872416227344481378195123080604433527599005696 106450914108664026890693142714805579954252965158697305477976108687929052196881648626784262827847 [4746324691036088,5569120979681082,6829410565989243]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n934 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab347 lab855) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n935 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n936 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n937 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab232 lab801) : False:=by
  exact c.finish lab232 lab801 h 281474439839743 34 6653182131791455422768864230980953079964046589073277263007104515043068597596268888547737468928 3326591065895766898133637539228540282202056729327268832241255844926723373326723346506512458343 [2886284229588547,4011118733819587,6845782684920158,27636862728509495]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n933 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab232 lab855) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n934 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n937 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n929 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab232 lab856) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n930 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n933 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n941 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab401 lab665) : False:=by
  exact c.finish lab401 lab665 h 1219767446077951 32 436022944189084822586580286241567741048523757261506298708433601497862543612069077879864522763665408 218011472094543193651539892257344002088045267459202363981715086273352095865438358304217466453716903 [8917100457830356,11196258627731717]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n942 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab353 lab1092) : False:=by
  exact c.finish lab353 lab1092 h 721835618979967 33 851607312869306294114414621565561994235397963401379489664909377925512780492322417734110396022784 425803656434656411720258933657466689265197262475987439242361915674682617712551674427622973863033 [4304125859285418,5094158288380160,6331249177847309]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n940 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab353 lab1099) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n941 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n942 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n943 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab279 lab1094) : False:=by
  exact c.finish lab279 lab1094 h 245191092879871 34 26612728527165821691075456923923812319856186356293109052028418060172274390385075554190949875712 13306364263583077097455998994405178913941441072327031923998610243497068534868385360752220588377 [2721270164387714,3921235919952946,7377925739972679,119778602500061296]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n943
