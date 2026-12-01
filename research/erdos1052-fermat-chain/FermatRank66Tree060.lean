import BinaryChildSieveSets10
import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets13
import FermatRank60Sets17
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank62Sets20
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank64Sets11
import FermatRank66Sets00
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Tree057
import FermatRank66Tree058
import FermatRank66Tree059

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1896 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab32 FermatRank60Midwindow.lab1436) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n1897 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1908 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1894 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab32 FermatWindowSuccessorSieve.s1227) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n1895 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1896 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1971 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab938 FermatRank62Midwindow.lab938) : False:=by
  exact _c.finish FermatRank62Midwindow.lab938 FermatRank62Midwindow.lab938 h 3000000000000001 36 57766538921495369434060633587632965130493461849738748356679288831808059904656617225079295249644767538780494172293321212892270833958912 28883269460747760180849464668189326860201931969170558538555461745913575759880388279852483023360831797493192908676656378049709932135183 [13778757984000175,15355025654133705,17471281888920060,20462358186127082,25012036782612041,32767800558801683,48962217512432205]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1972 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab381 FermatRank62Midwindow.lab381) : False:=by
  exact _c.finish FermatRank62Midwindow.lab381 FermatRank62Midwindow.lab381 h 3000000000000001 37 47358649476372128060612689495446728588085632892714778273748409609394366373985937297669398093951789740222960712187641856 23679324738186145310671880691491370633299790603637905713718550378187008148232161303056810566516996844841706398208302833 [10779171692152926,11615854332959699,12654204656999379,13977126627365903,15720181392526783,18121286032041696,21639797514802989,27292268078082809]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1970 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab381 FermatRank62Midwindow.lab938) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1971 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1972 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1973 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab102 FermatRank62Midwindow.lab768) : False:=by
  exact _c.finish FermatRank62Midwindow.lab102 FermatRank62Midwindow.lab768 h 1219767446077951 38 88212358721293747537979277773661033414463760131438781085886824148510333847228320869932692672967519127247781888 44106179360647181862393841997950457499041098664707658790042935681280483885098631545620971613245155661790650097 [5440021736394148,6001195890691643,6734498787593915,7733471872966143,9174429302358735,11434019442725008,15486650253035019,24870286001166480,70317065306399528]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1969 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab102 FermatRank62Midwindow.lab938) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1970 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1973 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1977 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab976 FermatRank62Midwindow.lab976) : False:=by
  exact _c.finish FermatRank62Midwindow.lab976 FermatRank62Midwindow.lab976 h 3000000000000001 36 924264622743925910944970137402127442087895389595819973706868621308928958474505875601268723994316280620487906756693139406276333343342592 462132311371964838982195501105428311175385028865960042198937865979775418838515047083710440041965503085332488856972487199221220954752623 [8832852369830028,9352386561434095,9973520456723069,10729287158608004,11668780437710183,12868266181132181,14453000092570057]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1978 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab429 FermatRank62Midwindow.lab429) : False:=by
  exact _c.finish FermatRank62Midwindow.lab429 FermatRank62Midwindow.lab429 h 3000000000000001 37 757738391621954048969803031927147657409370126283436452379974553750309861983774996762710369503228635843567371395002269696 378869195810978879247392118455680483990918281531497743575029043175791010488993622498335554181200658392840659837213072273 [7557927398268997,7890949383388438,8276471309561102,8727970174424386,9263967438940438,9910632872398752,10706186929762891,11708739548333625]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1976 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab429 FermatRank62Midwindow.lab976) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1977 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1978 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1979 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab228 FermatRank62Midwindow.lab853) : False:=by
  exact _c.finish FermatRank62Midwindow.lab228 FermatRank62Midwindow.lab853 h 1219767446077951 38 1411397739540699960607668444378576534631420162103020497374189186376165341555653133918923082767480306035964510208 705698869770355942219000076315858907616255223839019169529179796967510471781613012659660355891633852228048903057 [4497976959628824,4850287315735072,5287441735385955,5844284295722350,6577765134927680,7587775998547072,9067025609031875,11441463317799665,15876247964682704]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1975 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab228 FermatRank62Midwindow.lab976) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1976 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1979 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1982 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab60 lab377) : False:=by
  exact _c.finish lab60 lab377 h 1219767446077951 37 189434597905488512242450757981786914352342531570859113094993638437577465495943749190677592375807158960891842848750567424 94717298952744974894496032538259447655978701756801247208405247101696605456336639283504876675998311647230589989576088721 [4875723965173395,5318529516142808,5883381468239575,6628802657887285,7657850904051917,9170434969496615,11612025567155039,16217813443925297]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1983 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab319 lab283) : False:=by
  exact _c.finish FermatRank62Midwindow.lab319 lab283 h 980756872896511 38 1479957796136629001894146546732710268377676027897336821054637800293573949187060540552168690435993429381967522255863808 739978898068321141498168248403834135652905324512118140569653090869891638626088312296334021973763695858217537410081103 [4234467550121592,4651541165761876,5191260292327042,5917048197476255,6945166712456915,8514217132111708,11203503229544934,16878751215345612,36719343341480958]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1981 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab319 FermatRank62Midwindow.lab1666) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1982 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1983 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1984 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab88 FermatRank62Midwindow.lab1652) : False:=by
  exact _c.finish FermatRank60Midwindow.lab88 FermatRank62Midwindow.lab1652 h 721835618979967 39 2756636210040429610561852430426907294201992504107461908933963254640947932725885027185396646030234972726493184 1378318105020232071050136799139498280905198176699487270560593145051223312450074889116822567916835649720328527 [3113351362465656,3410721683189852,3792545649478933,4300755066219578,5010546336152497,6071526967967407,7830013197411402,11310636545849759,21470547439338777,512983632012186578]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1980 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab88 FermatRank62Midwindow.lab1666) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1981 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1984 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1974 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab88 FermatRank62Midwindow.lab1672) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1975 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1980 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1968 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab88 FermatRank60Midwindow.lab1106) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n1969 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1974 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1987 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab184 FermatRank62Midwindow.lab813) : False:=by
  exact _c.finish FermatRank62Midwindow.lab184 FermatRank62Midwindow.lab813 h 1219767446077951 38 336503443608450880195538626761097081811766663099055408805415436357537589444077762107592364017362667569152 168251721804227427547964352017397713438276227636039145603934674619010050410501054964067452888610534467727 [3216968880287512,3365921121077974,3538881780338735,3742164247363153,3984508193741797,4278369005810630,4642127327366470,5104088108068426,5710223883867819]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1989 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab363 FermatRank62Midwindow.lab920) : False:=by
  exact _c.finish FermatRank62Midwindow.lab363 FermatRank62Midwindow.lab920 h 1219767446077951 38 1411397739540699960607668444378576534631420162103020497374189186376165341555653133918923082767480306035964510208 705698869770359215612157640820515837633448745444128514808672491008345754840174888256589327323090293423829937807 [2903699163272436,3016240395647221,3144901782887127,3293414036904065,3466755307521458,3671720123870916,3917830975317380,4218860135480500,4595498186728008]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1990 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab82 FermatRank62Midwindow.lab1189) : False:=by
  exact _c.finish FermatRank62Midwindow.lab82 FermatRank62Midwindow.lab1189 h 828652498124287 39 2628933153191022501527645521571070951654427055461370381292308096543262417531857516465565343885645840384 1314466576595533122798367214775038620570774762424170584530889482037727214203928505217246081437594283663 [2343823862523327,2462304525766103,2600886515023046,2765159565238122,2962997652896391,3205858582039457,3511084748074329,3906237473366259,4437924168050479,5191686303425363]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1988 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab82 FermatRank62Midwindow.lab1234) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1989 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1990 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1986 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab82 FermatRank62Midwindow.lab1257) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n1987 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1988 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1993 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab255 FermatRank62Midwindow.lab872) : False:=by
  exact _c.finish FermatRank62Midwindow.lab255 FermatRank62Midwindow.lab872 h 1219767446077951 38 5384055097735214083128618028177553308988266609584886540886646981720601431105244193721477824277802681106432 2692027548867642779139845572958429260255936277153006937894346412382485372109884402410927315162509387439087 [2862450664912130,2970572966650186,3093931460060915,3235990799204370,3401352258746231,3596261479141126,3829415095694805,4113293840644644,4466471940033857]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1994 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab143 FermatRank62Midwindow.lab1657) : False:=by
  exact _c.finish FermatRank62Midwindow.lab143 FermatRank62Midwindow.lab1657 h 721835618979967 39 10515732612764090006110582086284283806617708221845481525169232386173049670127430065862261375542583361536 5257866306382136246960652192943333379622448715539095188984930639859725621656933925410017847702135895857 [2247347755855847,2379695050897975,2537187692677267,2727744159086173,2962997652896390,3260763838227960,3649777209449609,4179569554432158,4943442350687957,6140523555773413]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1992 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab143 FermatRank62Midwindow.lab1662) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1993 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1994 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1997 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab96 FermatRank64Midwindow.lab416) : False:=by
  exact _c.finish FermatRank64Midwindow.lab96 FermatRank64Midwindow.lab416 h 1219767446077951 38 22582363832651199369722695110057224554102722593648327957987026982018645464890450142702769324279684896575432163328 11291181916325763968525699922807467659994874004687866528752539750770686598793637616706372960610424274791130243567 [2611732058155756,2694847876696956,2788519902075628,2894895554137410,3016747079887991,3157716635868158,3322686547859789,3518356279305960,3754174555981409]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1998 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab213 FermatRank64Midwindow.lab586) : False:=by
  exact _c.finish FermatRank62Midwindow.lab213 FermatRank64Midwindow.lab586 h 828652498124287 39 42062930451056360024442328345137135226470832887381926100676929544692198680509720263449045502170333446144 21031465225528560733308374973112155565961041513502988436852494408504662665801738907388974403789531947503 [2154404290565245,2249096505039575,2358356033139560,2485824508452552,2636467717682223,2817237634705952,3038175779190673,3314344027770381,3669410254467939,4142819227932630]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1996 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab213 FermatRank62Midwindow.lab1275) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1997 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1998 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2000 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab59 FermatRank64Midwindow.lab881) : False:=by
  exact _c.finish FermatRank64Midwindow.lab59 FermatRank64Midwindow.lab881 h 721835618979967 39 44106179360646873768989638886830516707231880065719390542943412074255166923614160434966346336483759563623890944 22053089680323847693485194063643499821218495895632739455731987518570144674478987480282030645420839663753081137 [2093601935898054,2203815076850981,2333285331447837,2487542917302471,2674459755645663,2905635671227861,3198901521657628,3583152088413166,4108503014591385,4870153312935632]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2001 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s406 FermatRank64Midwindow.lab887) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s406 FermatRank64Midwindow.lab887 h 721835618979967 40 82154161037219453172738922549095967239200845483167824415384628016976950547870547389548916996426432512 41077080518610637713126836340941035364551641214920098738652102136551920568865741570280207850574819633 [1803353054275463,1875401543524109,1957734618194308,2052723643782082,2163529719252300,2294462289287634,2451552688188998,2643509581048124,2883390004874989,3191700490331811,3602593647632471]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n2001
