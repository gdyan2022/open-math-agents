import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash03
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank62Extra032
import FermatRank62Sets11
import FermatRank62Sets22
import FermatRank62Tree019

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n690 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1188 FermatRank60Midwindow.lab1188) : False:=by
  exact c.finish FermatRank60Midwindow.lab1188 FermatRank60Midwindow.lab1188 h 3000000000000001 35 468197503126209791629377454869483303327843139693682744678053448734225835518571888992240944123291024800874496 234098751563105299154344935764048758422562431383357780687885182092627052837848224826893828094746851802775817 [20314036020491564,24467238450417952,31241717155171206,44263294773346349,79566072015743292,533049342664991004]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n688 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1188 FermatRank60Midwindow.lab1239) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n689 c (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n690 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n692 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1233 FermatRank60Midwindow.lab1233) : False:=by
  exact c.finish FermatRank60Midwindow.lab1233 FermatRank60Midwindow.lab1233 h 3000000000000001 35 117049375781552447907344363717370825831960784923420686169513362183556458879642972248060236030822756200218624 58524687890776336086766539142441483236242992476192224519329488960285395935214943683871286123844893312919881 [18267257208211676,21482777729173805,26414162525807939,34934633128386120,53203985292851185,120322567764466053]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n693 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab25 FermatRank58Midwindow.lab25) : False:=by
  exact c.finish FermatRank58Midwindow.lab25 FermatRank58Midwindow.lab25 h 3000000000000001 36 58524687890776223953672181858685412915980392461710343084756681091778229439821486124030118015411378100109312 29262343945388180627301515396237286036822644636229004267179555947022435186926760876330709001952591122929921 [15345043555357003,17389567003629416,20245714736322326,24516461154684012,31598663373627720,45630663083846485,86696583589831192]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n691 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab25 FermatRank60Midwindow.lab1233) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n692 c (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n693 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n687 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab25 FermatRank60Midwindow.lab1239) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1604910353022967∈X
  · exact n688 c (admitChoice h (req 1604910353022967 hp) (FermatRank60Midwindow.kill1604910353022967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n691 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n679 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab25 FermatRank60Midwindow.lab1243) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n680 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n687 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n677 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab25 FermatRank58Midwindow.lab58) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n678 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n679 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n696 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab475 FermatRank60Midwindow.lab724) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n699 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1768 lab1768) : False:=by
  exact c.completeState row699 (by simpa only [same699] using h) (close699)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n701 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1778 lab1778) : False:=by
  exact c.completeState row701 (by simpa only [same701] using h) (close701)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n702 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab630 FermatRank60Midwindow.lab630) : False:=by
  exact c.finish FermatRank60Midwindow.lab630 FermatRank60Midwindow.lab630 h 3000000000000001 35 1115414204391271220624320746822701452347329081355071586397697860795277739479365021355087824454333141625750243198701142016 557707102195636549376131784921912872308890910196381261319353829869928398919064856252193305326926239426961142885436504189 [20786388543378011,25176590752394777,32444309734467798,46797707635254150,88454960143219590,1751568009027095679]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n700 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab630 lab1778) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n701 c (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n702 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n698 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab630 FermatRank60Midwindow.lab1255) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n699 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n700 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n704 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1766 lab1766) : False:=by
  exact c.finish lab1766 lab1766 h 3000000000000001 35 29262343945388111976836090929342706457990196230855171542378340545889114719910743062015059007705689050054656 14631171972694084916846160276293766883985105378233742768263497728224539486270138878462699607678161544341599 [17701999466127149,20683222233072437,25181015004593158,32747367639792875,48148275840243032,96614899578597356]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n706 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1776 lab1776) : False:=by
  exact c.finish lab1776 lab1776 h 3000000000000001 35 1828896496586756998552255683083919153624387264428448221398646284118069669994421441375941187981605565628416 914448248293380395461967746490562731919567560948908922233411973729601701825058557136608132222197332914779 [16878983070495181,19537408136901107,23455525249125034,29806685814437042,41877670197502104,73724932575178310]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n707 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab28 FermatRank58Midwindow.lab28) : False:=by
  exact c.finish FermatRank58Midwindow.lab28 FermatRank58Midwindow.lab28 h 3000000000000001 36 914448248293378499276127841541959576812193632214224110699323142059034834997210720687970593990802782814208 457224124146690394354706464261195858077742494419188783742047535336872772625233914263099374826407180619139 [14379164115852802,16126882631478404,18508881843199826,21946996793545022,27343667404307198,37038987846550111,59568416973030089]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n705 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab28 lab1776) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n706 c (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n707 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n703 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab28 FermatRank60Midwindow.lab1248) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n704 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n705 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n697 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab28 FermatRank60Midwindow.lab1255) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n698 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n703 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n695 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab28 FermatRank58Midwindow.lab66) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n696 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n697 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n711 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab728 FermatRank60Midwindow.lab728) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n712 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab477 FermatRank60Midwindow.lab477) : False:=by
  exact c.completeState row712 (by simpa only [same712] using h) (close712)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n710 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab477 FermatRank60Midwindow.lab728) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n711 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n712 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n714 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab900 FermatRank60Midwindow.lab1257) : False:=by
  exact c.finish lab900 FermatRank60Midwindow.lab1257 h 1899534375366751 35 4678386259135126445749471005681443992386211755243902175114209728325076603809258626529730282460107313253450748049284994762276864 2339193129567570142646920460421203957947408641464162388407611311008901883397467218650390678452696104852544565953959634558298749 [11831568633551314,13981741651720983,17320125013270155,23207691335788606,36367543148256269,92034811308426571]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n715 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab433 lab1785) : False:=by
  exact c.finish FermatRank60Midwindow.lab433 lab1785 h 1899534375366751 36 3835473945609910613027860110290807220861691000370649044402613852030778044568140914624437814258000075168763871232 1917736972804962551754968565171358412629530106217704294346149522964334942525490506938472735684352094631334861699 [9528810795116946,10764026828324967,12476485351111436,15008994287778872,19136045514177598,27055520893318524,48438095888820991]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n713 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab433 FermatRank60Midwindow.lab1257) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n714 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n715 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n709 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab433 FermatRank60Midwindow.lab1272) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n710 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n713 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n719 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab876 FermatRank60Midwindow.lab876) : False:=by
  exact c.finish FermatRank60Midwindow.lab876 FermatRank60Midwindow.lab876 h 3000000000000001 34 1169614411411051871776897740552310161319790496076277224923934795247041875396146326472774252020218097643628699016212427908841472 584807205705527228004058726029328606265918567502283121808064500097118682206596159240063653257751162020752764914695617268629037 [15388286343980967,17589310772726460,20741426589176293,25631002361200375,34241124157374871]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n720 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab535 FermatRank60Midwindow.lab535) : False:=by
  exact c.finish FermatRank60Midwindow.lab535 FermatRank60Midwindow.lab535 h 3000000000000001 35 958883117574450347312953445618166476568651745190777688686424652177967455699395184027640461094003871636715995136 479441558787226626029364964134084275230528298722761789786547964505577960657774311209834901533052818997228562387 [11553819747952157,12611426289575847,13967458600610934,15768975072269014,18278648229185624,22016174783246643]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n718 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab535 FermatRank60Midwindow.lab876) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n719 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n720 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n722 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab718 FermatRank60Midwindow.lab718) : False:=by
  exact c.finish FermatRank60Midwindow.lab718 FermatRank60Midwindow.lab718 h 3000000000000001 35 2284403147287210687064253399516230783827715812648978954929560146966878662883098293892137210976988471960212302766039898259456 1142201573643609245579703152176883630327112476527941089662201773295021855641594418159399057118543598509223663693081303551149 [10245148039397258,11028512824367169,12001812914242425,13243655739992933,14882967521494975,17146927301713873]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n722
