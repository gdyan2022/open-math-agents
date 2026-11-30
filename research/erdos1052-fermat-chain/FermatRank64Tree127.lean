import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets10
import FermatRank60Sets14
import FermatRank60Sets18
import FermatRank62Sets05
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets10
import FermatRank62Sets12
import FermatRank62Sets15
import FermatRank62Sets17
import FermatRank62Sets20
import FermatRank62Sets23
import FermatRank64Extra428
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank64Tree126

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4111 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab316 FermatRank62Midwindow.lab1428) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n4112 c card cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4115 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4103 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab316 FermatRank60Midwindow.lab1145) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n4104 c card cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4111 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4101 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab316 FermatRank60Midwindow.lab1150) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4102 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4103 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4125 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab967 FermatRank62Midwindow.lab967) : False:=by
  exact c.completeState row4125 (by simpa only [same4125] using h) (close4125)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4126 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab418 FermatRank62Midwindow.lab418) : False:=by
  exact c.completeState row4126 (by simpa only [same4126] using h) (close4126)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4124 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab418 FermatRank62Midwindow.lab967) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n4125 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4126 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4129 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1213 FermatRank62Midwindow.lab1213) : False:=by
  exact c.finish FermatRank62Midwindow.lab1213 FermatRank62Midwindow.lab1213 h 3000000000000001 34 484603033218590817789532272713363863736515256309576029176729188123910312093664473838089173219637680455129398148914148026604315038299558248448 242301516609295995337639222656212040909890529638950937698714410608660500954122144764214059634263386053489882583233717022915029158968515691237 [14047833033352836,15812407110211609,18247806311590646,21826342209440590,27599688702667876]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4130 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab621 FermatRank62Midwindow.lab621) : False:=by
  exact c.finish FermatRank62Midwindow.lab621 FermatRank62Midwindow.lab621 h 3000000000000001 35 397291331865583469496812845830899727732449223549270019871161975194174426100668527740565606261642360896244031120281376416333824 198645665932792378386291286518415780736038352276861807722306400883319683790664546144190150486913076406930539909028753097634587 [10802033987047077,11696722480475796,12823183802124357,14284881935964164,16257628349794414,19066214921670027]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4128 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab621 FermatRank62Midwindow.lab1213) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n4129 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4130 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4132 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab846 FermatRank62Midwindow.lab846) : False:=by
  exact c.finish FermatRank62Midwindow.lab846 FermatRank62Midwindow.lab846 h 3000000000000001 35 946490299255060190995180220143288796360381359979640681985799195554512328307938425465017916444604844638924605759597945364461552809178824704 473245149627531811995887722543585894752318128789775401216734084338667808623948518814018506473635602212570582843382533012241447526512520549 [9649633943711092,10322589235551373,11147089842505455,12180821591021974,13515002526482711,15302890684354686]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4133 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab378 FermatRank60Midwindow.lab378) : False:=by
  exact c.finish FermatRank60Midwindow.lab378 FermatRank60Midwindow.lab378 h 3000000000000001 36 775959632549967713860962589513476030727439889744668007560863232801121925977868218243292199729770236125476623281799563313152 387979816274985582241417124541201428716607129569095877362588254878198062327971082495581565653640606824576333135554089273499 [8095510841459978,8508412840231567,8994132392771622,9573794963611384,10277572621277017,11150107189055208,12260366049994157]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4131 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab378 FermatRank62Midwindow.lab846) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n4132 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4133 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4127 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab378 FermatRank62Midwindow.lab1213) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n4128 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4131 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4123 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab378 FermatRank60Midwindow.lab871) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4124 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4127 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4138 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1615 FermatRank62Midwindow.lab1615) : False:=by
  exact c.finish FermatRank62Midwindow.lab1615 FermatRank62Midwindow.lab1615 h 3000000000000001 33 254071555080108542677238296196344113390690110700034997185008992583108689706963159659624096448977400210458881896697900840572323122799998794962305024 127035777540054534909436329246152409968915973265006410719574618312836192562516482304047035103916290598958410622354423702862819052443726798349289903 [15905329367099777,18375566177850854,22015331647449747,27912785876941995]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4139 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab506 lab506) : False:=by
  exact c.finish lab506 lab506 h 3000000000000001 34 127035777540054271338619148098172056695345055350017498592504496291554344853481579829812048224488700105229440948348950420286161561399999397481152512 63517888770027311452192866540019343253082815879959595767867509267522553406392695553150156498498613168929541263821969112862650055241543810433040997 [12285657043112015,13557253023104337,15232378829884178,17539345726123438,20918730834508254]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4137 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab506 FermatRank62Midwindow.lab1615) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n4138 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4139 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4140 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab548 lab714) : False:=by
  exact c.finish FermatRank62Midwindow.lab548 lab714 h 1443671237959933 35 104147538900571513027772506657495378226695169258099840089105884825301660755733650536022830287851975054784995293995041139283413958656 52073769450285943317242479491862889685787377347388875892545503303113025430268559657752410621899114865000162794130137346604847592347 [9756687286460770,11745990824026140,14986878318871917,21202616132623036,37963712831042804,242148817780330077]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4136 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab548 FermatRank62Midwindow.lab1615) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n4137 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4140 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4143 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab644 lab644) : False:=by
  exact c.finish lab644 lab644 h 3000000000000001 34 8130289762563473365671625478283011628502083542401119909920287762659478070622821109107971086367276806734684220694332826898314339929599961438793760768 4065144881281749419711274283868804043449190655431478667435649716188287808257520833228616006261313946040512328864526905620913849760624922565326154621 [10851556677371860,11786313313736114,12973721454855950,14532219394195292,16667984431062435]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4144 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab295 lab295) : False:=by
  exact c.finish lab295 lab295 h 3000000000000001 35 6665442489636576833777440426079704206508490832518389765702776628819306288366953634305461138422526403506239698815682632914138493353984 3332721244818301591200559763531456970300345311182863335806417591750388254387784602681414575723719551085865482376410794459085975575171 [8853991387881137,9393079698266769,10041526994943222,10836366216175404,11833478837486188,13121334758716076]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4142 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab295 lab644) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n4143 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4144 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4147 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab663 lab663) : False:=by
  exact c.finish lab663 lab663 h 3000000000000001 34 127035777540054271338619148098172056695345055350017498592504496291554344853481579829812048224488700105229440948348950420286161561399999397481152512 63517888770027334685460240543092809075873373359526824789072448233354197131553817037116747783426853659099177804615229075174051540152359739601494861 [10851421911983131,11786149513478417,12973516786405275,14531954316693641,16667624089695794]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4148 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab309 lab309) : False:=by
  exact c.finish lab309 lab309 h 3000000000000001 35 104147538900571513027772506657495378226695169258099840089105884825301660755733650536022830287851975054784995293995041139283413958656 52073769450285962364535017678127917436522259889392455640625792634665686896753753893697451500652070703952733823961563178873707807411 [8853904234455130,9392978723927126,10041408101191644,10836223428659175,11833303071301744,13121111449843951]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4146 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab309 lab663) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n4147 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4148 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4149 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab432 lab841) : False:=by
  exact c.finish FermatRank60Midwindow.lab432 lab841 h 1219767446077951 36 813652647660714945529472708261682642396056009828905000696139725197669224654169144812678361623843555115507775734336258900651671552 406826323830359495765636816513063834569628788966018452286213857944167854621579198622900951787133917123465077629225595546699663621 [7239614996980709,8428024767002847,10201071179588414,13130905666895845,18897714043941533,35489487780316766,558974713709665783]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4145 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab432 lab867) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n4146 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4149 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4141 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab432 FermatRank62Midwindow.lab1884) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n4142 c card cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4145 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4135 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab432 FermatRank60Midwindow.lab1500) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n4136 c card cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4141 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4152 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab275 lab758) : False:=by
  exact c.finish lab275 lab758 h 1219767446077951 35 99322832966395867374203211457724931933112305887317504967790493798543606525167131935141401565410590224061007780070344104083456 49661416483198228339466254753179542964328690104842193931140685232453694240121106544375130075862926165532304980633178754473499 [5898983973817206,6649200478442520,7685914718115520,9211973468768346,11680871725378559,16356946862091848]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4153 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab180 lab731) : False:=by
  exact c.finish lab180 lab731 h 1219767446077951 36 193989908137491928465240647378369007681859972436167001890215808200280481494467054560823049932442559031369155820449890828288 96994954068746656776943017705099177151070930419222596805835584881497631152986318093281103912662802011287216746106548122523 [5042014253891524,5537821158061240,6181428409354665,7050501073383868,8288673798370434,10194479127260598,13507227274105823]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4151 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab180 lab758) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n4152 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4153 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n4151
