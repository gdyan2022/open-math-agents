import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets10
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank64NineGate
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank70Links0363

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6264 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab167 FermatRank62Midwindow.lab804) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6266 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab332 FermatRank62Midwindow.lab909) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6269 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1180 FermatRank62Midwindow.lab1180) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6270 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab598 FermatRank62Midwindow.lab598) : False:=by
  exact _c.completeState row6270 (by simpa only [same6270] using h) (close6270)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6268 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab598 FermatRank62Midwindow.lab1180) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6269 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6270 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6272 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab738 FermatRank62Midwindow.lab738) : False:=by
  exact _c.completeState row6272 (by simpa only [same6272] using h) (close6272)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6273 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab146 FermatRank60Midwindow.lab146) : False:=by
  exact _c.completeState row6273 (by simpa only [same6273] using h) (close6273)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6271 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab146 FermatRank62Midwindow.lab738) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6272 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6273 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6267 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab146 FermatRank62Midwindow.lab1180) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n6268 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6271 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6265 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab146 FermatRank62Midwindow.lab1229) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6266 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6267 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6263 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab146 FermatRank60Midwindow.lab817) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6264 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6265 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6277 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab808 FermatRank62Midwindow.lab808) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6278 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab179 FermatRank62Midwindow.lab179) : False:=by
  exact _c.completeState row6278 (by simpa only [same6278] using h) (close6278)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6276 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab179 FermatRank62Midwindow.lab808) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6277 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6278 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6281 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab913 FermatRank62Midwindow.lab913) : False:=by
  exact _c.completeState row6281 (by simpa only [same6281] using h) (close6281)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6282 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab343 FermatRank62Midwindow.lab343) : False:=by
  exact _c.completeState row6282 (by simpa only [same6282] using h) (close6282)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6280 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab343 FermatRank62Midwindow.lab913) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6281 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6282 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6285 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1185 FermatRank62Midwindow.lab1185) : False:=by
  exact _c.completeState row6285 (by simpa only [same6285] using h) (close6285)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6286 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab253 FermatRank64Midwindow.lab253) : False:=by
  exact _c.finish FermatRank64Midwindow.lab253 FermatRank64Midwindow.lab253 h 3000000000000001 41 18274946324746587678708871115943140595258639668921492871539881751269830483629916509881758915859794192396291984567519510790144 9137473162373328148422182242863586116969684689471393169431184926974486265777121851938847083383547554033198191326431049914931 [10919457282353748,11691011143508201,12629130030960243,13794278268989627,15280214157511554,17240564366982969,19945686593435180,23919539774609008,30328131146391849,42397282011652140,73558718196729543,340527168151637024]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6284 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab253 FermatRank62Midwindow.lab1185) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6285 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6286 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6288 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab354 FermatRank64Midwindow.lab354) : False:=by
  exact _c.finish FermatRank64Midwindow.lab354 FermatRank64Midwindow.lab354 h 3000000000000001 41 43537469933101172785118035744859078918608496707180188308392921607833369625283581828733644700320962748347578849163809455102872401869799424 21768734966550676552464661557025446512440561702803054693285882735484074655297028713992297862249143979937137358774079231622708471170460237 [9899279810205698,10503147771572504,11222864075675634,12095302954150144,13174845388202279,14545167933261265,16342040312070596,18801336255633947,22372141637116177,28027999777734152,38348201771402621,63151410773164063]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6289 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab177 FermatRank60Midwindow.lab177) : False:=by
  exact _c.finish FermatRank60Midwindow.lab177 FermatRank60Midwindow.lab177 h 3000000000000001 42 35693254540520679059978263898326446475114530603362290764726331545448887663339680683362810382538660532024007782358436544512 17846627270260428076812759051129665196562356174789913574316553929782878432317600610333642710672101505648426998852106353587 [8465107099804728,8858715463842069,9313421169045051,9844646824277218,10473482702512985,11229553647963396,12155822072808534,13317045909815097,14815607724255866,16823483268224813,19653478365615470,23940494588021350,31199825426901892]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6287 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab177 FermatRank64Midwindow.lab354) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6288 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6289 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6283 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab177 FermatRank62Midwindow.lab1185) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n6284 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6287 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6279 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab177 FermatRank62Midwindow.lab1232) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6280 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6283 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6275 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab177 FermatRank60Midwindow.lab824) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6276 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6279 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6292 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab801 FermatRank62Midwindow.lab801) : False:=by
  exact _c.finish FermatRank62Midwindow.lab801 FermatRank62Midwindow.lab801 h 3000000000000001 41 451314858045388573913962828318015394147762599743103457772803528710171510133559299262734178996504286051640965103490177955039497158656 225657429022695612294805160459536263591180026960235266812640782077261685927769800901230908130094780071718215209206824160373556062013 [6980827396729871,7220352195340279,7490546595056031,7797704082028005,8149966492001583,8558056338092683,9036387286986946,9604802041260378,10291394175154036,11137294196298486,12205224314336922,13595807141837818]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6293 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab157 FermatRank62Midwindow.lab157) : False:=by
  exact _c.finish FermatRank62Midwindow.lab157 FermatRank62Midwindow.lab157 h 3000000000000001 42 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151110467036645236426126698553100280626215816254491704957674204919397511903723123858224085481820433435156163 [6275158806979747,6446820271944581,6637471705519951,6850448743772841,7089916825657095,7361146341683914,7670905040332531,8028030448781645,8444286628036620,8935684909502828,9524590848776484,10243223566449930,11139753875270011]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6291 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab157 FermatRank62Midwindow.lab801) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6292 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6293 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6296 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab899 FermatRank62Midwindow.lab899) : False:=by
  exact _c.finish FermatRank62Midwindow.lab899 FermatRank62Midwindow.lab899 h 3000000000000001 41 1892951714359205477121629946665565239735537263152897805350300931683187205639228303134883017901753913003541906497429267357533983090539495424 946475857179609503613187808236850314522834347400942157962734679697218160080771742857190097272766850847409537280930883661854982101950601533 [5736172908311497,5870017771628469,6017630651219020,6181251114607810,6363632307130447,6568197122317753,6799255048981367,7062309103072698,7364499753456988,7715262910441111,8127332926677327,8618321877042473]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6297 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab300 FermatRank62Midwindow.lab300) : False:=by
  exact _c.finish FermatRank62Midwindow.lab300 FermatRank62Midwindow.lab300 h 3000000000000001 42 1551895585052556085740636411991856970863893697127014130750834881818036423421443506745575708423950507185841157922883750592512 775947792526284225196457183198641686519740935351247136260406161207374310765542194965830656898007905444258694409889566911683 [5271447437985786,5370627089554447,5478863270292106,5597455814092418,5727965797097624,5872284640799632,6032726375146673,6212152653221551,6414144934288432,6643245991344812,6905305648889901,7207987299624862,7561529757226465]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6295 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab300 FermatRank62Midwindow.lab899) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6296 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6297 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n6295
