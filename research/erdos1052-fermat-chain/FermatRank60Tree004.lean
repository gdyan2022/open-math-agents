import BinaryChildSieveSets11
import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank58Clash00
import FermatRank60Case181
import FermatRank60Case203
import FermatRank60Clash01
import FermatRank60Context
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Sets17
import FermatRank60Tree003

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n175 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab486 lab772) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n177 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab490 lab763) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n179 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab514 lab753) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n181 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab615 lab615) : False:=by
  exact c.completeState row181 (by simpa only [row181_eq] using h) (close181)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n182 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab229 lab229) : False:=by
  exact c.finish lab229 lab229 h 3000000000000001 33 241859519701341279140734914448512240177282092655123180654673774935332749222149206771368920032305217536 120929759850670743295017675006096486713114247869292024817900498498460521790166030418171733055007977919 [38473806049894969,61022924782527235,162252903351393358]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n180 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab229 lab615) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n181 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n182 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n178 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab229 lab753) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n179 c (admitChoice h (req 828648012613111 hp) (kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n180 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n176 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab229 lab763) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n177 c (admitChoice h (req 609883723038847 hp) (kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n178 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n174 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab229 lab772) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:562956395855863∈X
  · exact n175 c (admitChoice h (req 562956395855863 hp) (kill562956395855863 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n176 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n185 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab487 lab773) : False:=by
  exact c.finish lab487 lab773 h 2431885769555494 32 30958018521771683730014069049409566742692107859855767123798243191722591900435098466735221764135067844608 15479009260885848230030200771174386939922554251875013199589861602770295853840119009522187085073704621569 [77820344625775835,1312474523550062269342461131649581]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n187 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab492 lab767) : False:=by
  exact c.finish lab492 lab767 h 1825206456412136 32 495328296348346939680225104790553067883073725757692273980771891067561470406961575467763548226161085513728 247664148174173605531144821158170377124463575595406221832458030644593263085241583542650366608029689711943 [58406606605188372,277979657539170453049946104507379]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n189 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab516 lab756) : False:=by
  exact c.finish lab516 lab756 h 1219767446077951 32 47783361050150854348755685423004122762111098868500918142144226585748711649810669697322680705503071732406157312 23891680525075450606263591906461305692021680845512183003306443602756222990101101703028713022153940316911175169 [32627923547667572,192634381334151152]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n190 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab358 lab651) : False:=by
  exact c.finish lab358 lab651 h 1219767446077951 33 3869752315221460466251758631176195842836513482481970890474780398965323987554387308341902720516883480576 1934876157610734465744937918408015004331455960181492665620837606189794146619328858711635092507080195129 [15085438192548164,23396744817619736,56581400148740627]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n188 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab358 lab756) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n189 c (admitChoice h (req 828648012613111 hp) (kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n190 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n186 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab358 lab767) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n187 c (admitChoice h (req 609883723038847 hp) (kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n188 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n184 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab358 lab773) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:562956395855863∈X
  · exact n185 c (admitChoice h (req 562956395855863 hp) (kill562956395855863 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n186 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n192 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab482 lab774) : False:=by
  exact c.finish lab482 lab774 h 562956395855863 33 61916037043543367460028138098819133485384215719711534247596486383445183800870196933470443528270135689216 30958018521771796059350265307650880808704204131711614777426541655007908015587354854516186166058686100009 [9094815707212377,17277645168861829,409145125411180458]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n193 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s465 lab1366) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s465 lab1366 h 562956395855863 34 120929759850670639570367457224256120088641046327561590327336887467666374611074603385684460016152608768 60464879925335706709303650341126916781029222908304355244032812035941609427033911090059255842953752799 [5313201766478873,7138502689337812,11241948389637977,28968032797888041]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n191 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s465 lab1367) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:360917808476671∈X
  · exact n192 c (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n193 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n183 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s465 lab1368) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n184 c (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n191 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n173 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s465 lab1369) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n174 c (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n183 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n171 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s465 lab1370) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n172 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n173 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n169 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s465 FermatWindowSuccessorSieve.s1214) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n170 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n171 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n196 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab121 lab908) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n199 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab491 lab764) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n201 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab515 lab754) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n203 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab616 lab616) : False:=by
  exact c.completeState row203 (by simpa only [row203_eq] using h) (close203)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n204 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab230 lab230) : False:=by
  exact c.finish lab230 lab230 h 3000000000000001 33 8310356622792093026770665649320569960922368707835360911328728940773062678031626437486289832985067279696177135616 4155178311396050077616806580714206123302189352130309186794798442259085191591204243318176886877600248995020441153 [38471374624715126,61016617196806237,162206880656061692]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n202 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab230 lab616) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n203 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n204 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n200 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab230 lab754) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n201 c (admitChoice h (req 828648012613111 hp) (kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n202 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n198 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab230 lab764) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n199 c (admitChoice h (req 609883723038847 hp) (kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n200 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n208 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab520 lab768) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n208
