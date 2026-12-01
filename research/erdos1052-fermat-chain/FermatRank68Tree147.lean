import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets03
import FermatRank60Sets10
import FermatRank60Sets14
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets08
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank62Sets17
import FermatRank62Sets19
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank68Extra0628
import FermatRank68Extra0630
import FermatRank68Tree146

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4763 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab241 FermatRank60Midwindow.lab241) : False:=by
  exact _c.completeState row4763 (by simpa only [same4763] using h) (close4763)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4761 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab241 FermatRank62Midwindow.lab754) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4762 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4763 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4757 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab241 FermatRank62Midwindow.lab1191) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4758 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4761 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4755 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab241 FermatRank62Midwindow.lab1238) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4756 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4757 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4753 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab241 FermatRank60Midwindow.lab844) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n4754 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4755 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4766 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab257 FermatRank62Midwindow.lab874) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4770 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1589 FermatRank62Midwindow.lab1589) : False:=by
  exact _c.completeState row4770 (by simpa only [same4770] using h) (close4770)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4771 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1105 FermatRank62Midwindow.lab1105) : False:=by
  exact _c.completeState row4771 (by simpa only [same4771] using h) (close4771)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4769 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1105 FermatRank62Midwindow.lab1589) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4770 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4771 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4773 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1554 FermatRank62Midwindow.lab1554) : False:=by
  exact _c.completeState row4773 (by simpa only [same4773] using h) (close4773)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4774 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab528 FermatRank62Midwindow.lab528) : False:=by
  exact _c.completeState row4774 (by simpa only [same4774] using h) (close4774)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4772 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab528 FermatRank62Midwindow.lab1554) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4773 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4774 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4768 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab528 FermatRank62Midwindow.lab1589) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4769 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4772 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4777 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1400 FermatRank62Midwindow.lab1400) : False:=by
  exact _c.completeState row4777 (by simpa only [same4777] using h) (close4777)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4778 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab669 FermatRank62Midwindow.lab669) : False:=by
  exact _c.completeState row4778 (by simpa only [same4778] using h) (close4778)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4776 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab669 FermatRank62Midwindow.lab1400) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4777 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4778 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4780 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab790 FermatRank62Midwindow.lab790) : False:=by
  exact _c.completeState row4780 (by simpa only [same4780] using h) (close4780)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4781 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab301 FermatRank60Midwindow.lab301) : False:=by
  exact _c.finish FermatRank60Midwindow.lab301 FermatRank60Midwindow.lab301 h 3000000000000001 40 17019610363478206518826323249808527279969011113646819146401236870703232364608770943971921577953417788817770773741568 8509805181739134727388429182512317481150933022628788789888034077155292376108320128148100709370927748008518466539559 [10817099110297635,11591564114818170,12536361990312359,13714629282184904,15225104777287263,17231342571473915,20025336991415503,24184403929083830,31032336827088191,44422212281794327,82300971146595488]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4779 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab301 FermatRank62Midwindow.lab790) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4780 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4781 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4775 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab301 FermatRank62Midwindow.lab1400) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n4776 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4779 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4767 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab301 FermatRank62Midwindow.lab1700) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n4768 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4775 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4765 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab301 FermatRank60Midwindow.lab1125) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n4766 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4767 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4785 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab961 FermatRank62Midwindow.lab961) : False:=by
  exact _c.completeState row4785 (by simpa only [same4785] using h) (close4785)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4786 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab411 FermatRank62Midwindow.lab411) : False:=by
  exact _c.completeState row4786 (by simpa only [same4786] using h) (close4786)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4784 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab411 FermatRank62Midwindow.lab961) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4785 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4786 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4789 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1207 FermatRank62Midwindow.lab1207) : False:=by
  exact _c.completeState row4789 (by simpa only [same4789] using h) (close4789)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4790 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab615 FermatRank62Midwindow.lab615) : False:=by
  exact _c.finish FermatRank62Midwindow.lab615 FermatRank62Midwindow.lab615 h 3000000000000001 39 34856162024403366950556310015607863869376534760748685611829733111200219882718762893254495391648599631498794544622731264 17428081012201739937606178582310423494590837030383739096291673987814068399859286293110247162461655023162086832466580793 [12038029306763214,13074595797956299,14379730703558190,16073344933654371,18359214928636906,21613838346207657,26618636246001304,35304516896104374,54094965612473571,125139252072825532]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4788 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab615 FermatRank62Midwindow.lab1207) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4789 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4790 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4792 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab840 FermatRank62Midwindow.lab840) : False:=by
  exact _c.finish FermatRank62Midwindow.lab840 FermatRank62Midwindow.lab840 h 3000000000000001 39 83039866665206625236732753530179667437112807855066962762242934540475932727473758771254491165908118216327377758296476523000122834944 41519933332603463198002995553609972450768622215451111059765830888120691197939278718994956135457826327447582688767022576718333552711 [10753628022565504,11538404293304593,12499931000714614,13705498501599749,15261519174502319,17346794167669182,20286681475485990,24741955467677678,32291117074512183,47871092279412785]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4793 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab215 FermatRank62Midwindow.lab215) : False:=by
  exact _c.finish FermatRank62Midwindow.lab215 FermatRank62Midwindow.lab215 h 3000000000000001 40 68078441453912826075305292999234109119876044454587276585604947482812929458435083775887686311813671155271083094966272 34039220726956564393436029118764693237215477886197765719891846377813071985315446715625522398577032716575799163832761 [8995816338489630,9481719309001451,10053322972422303,10735493253361192,11563745825756792,12590631211272793,13897339635399459,15616289204103921,17979096268137788,21430871381383122,26949865976470162]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4791 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab215 FermatRank62Midwindow.lab840) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4792 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4793 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4787 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab215 FermatRank62Midwindow.lab1207) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4788 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4791 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n4787
