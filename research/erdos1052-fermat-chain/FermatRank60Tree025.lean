import BinaryChildSieveSets11
import BinaryChildSieveSets31
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank58Sets00
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Context
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank60Tree024

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n854 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab530 lab784) : False:=by
  exact c.finish lab530 lab784 h 1219767446077951 33 218011472094542411293290143120783870524261878630753149354216800748931271806034538939932261381832704 109005736047271413172737375549630053432692668133165894474509068973004633561007644254828734006564569 [17333672357164162,29520825925672491,117356625993349948]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n852 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab530 lab894) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n853 c (admitChoice h (req 980756872896511 hp) (kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n854 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n855 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1349) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s469 lab1349 h 980756872896511 34 425803656434653147057207310782780997117698981700689744832454688962756390246161208867055198011392 212901828217327235778346783506806471045803530013101341267503497679175196278930102997400611117913 [10930411426356373,15782173832276095,29868968193453816,599319603198415807]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n851 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1353) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n852 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n855 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n847 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1422) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n848 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n851 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n837 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1449) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:562956395855863∈X
  · exact n838 c (admitChoice h (req 562956395855863 hp) (kill562956395855863 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n847 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n835 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1450) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n836 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n837 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n833 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1452) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n834 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n835 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n831 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1461) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n832 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n833 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n829 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1462) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n830 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n831 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n827 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1463) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n828 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n829 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n825 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1464) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n826 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n827 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n823 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 lab1465) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n824 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n825 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n821 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s469 FermatWindowSuccessorSieve.s1242) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n822 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n823 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n858 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab122 lab1112) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n860 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab207 lab1414) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n862 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab246 lab858) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n864 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab308 lab1100) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n866 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab339 lab1443) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n868 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab373 lab867) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n870 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab426 lab1417) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n873 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab543 lab1086) : False:=by
  exact c.finish lab543 lab1086 h 1928617379294407 32 958839224728280539669635835909883561449207624995925996916491015027365889350076703204343335414760603659609833472 479419612364140518416842279644570526294919361869619861294905667207716299254283806787670423657962892383744468921 [61715756137421053,1591140800344258565840845417662943]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n874 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab500 lab1060) : False:=by
  exact c.finish lab500 lab1060 h 1219767446077951 33 1872732860797422929042257492011491330955483642570167962727521513725324002636868560945983076981954304022675456 936366430398713080019750264910455991312583009804541677169588828832705169587225599126373199195541147994741817 [19127278594707198,35341299450465522,362031823676422136]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n872 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab500 lab1086) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n873 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n874 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n877 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab557 lab895) : False:=by
  exact c.finish lab557 lab895 h 1219767446077951 32 61365710382609954538856693498232547932749287999739263802655424961751416918404909005077973466544678634215029342208 30682855191305004400510953769111842635142701985507969796644810364299512048693113453694438313828801936599358146353 [36189170198011646,481261609791957256]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n878 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab531 lab785) : False:=by
  exact c.finish lab531 lab785 h 1219767446077951 33 7490931443189691716169029968045965323821934570280671850910086054901296010547474243783932307927817216090701824 3745465721594852988938592753362637853172005110127373629739807787486986907047388659454193629287660845071249703 [17333178812052564,29519349684528328,117332547106057429]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n876 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab531 lab895) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n877 c (admitChoice h (req 980756872896511 hp) (kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n878 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n880 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab548 lab888) : False:=by
  exact c.finish lab548 lab888 h 1219767446077951 33 119854903091035067458704479488735445181150953124490749614561376878420736168759587900542916926845075457451229184 59927451545517659038906688579020885043355468229173718281264913774060319165917411888821907692329933266165544881 [15781764684268845,25173213184577355,68680694394431335]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n882 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab582 lab1344) : False:=by
  exact c.finish lab582 lab1344 h 2887385612654527 33 17846082646883823136754643431796283120531178082994004004631264404197876259818647552158799217440320799401122413743601352704 8923041323441932009398155729886132864872275018488994507488488349584741301160444705159735742566750547445291878598181544281 [14405364881953441,16456849276400279,19397488162831076,23965279108226091]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n883 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1331) : False:=by
  exact c.finish FermatRank58Midwindow.lab4 lab1331 h 2887385612654527 34 14630725474979866633142636656339776023089715957579437208808761825979093770600535632390492788921518000177152 7315362737489956072042995123608430317127740648719173963083599150250163065754826058885556859213442645617831 [10930220942345461,11937890250503306,13234222948123576,14963994180734579,17388226493591027]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n881 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1344) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n882 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n883 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n879 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab4 lab1350) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n880 c (admitChoice h (req 980756872896511 hp) (kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n881 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n879
