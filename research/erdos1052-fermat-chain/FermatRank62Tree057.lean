import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Sets01
import FermatRank60Sets13
import FermatRank60Sets17
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets15
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank62Sets23
import FermatRank62Tree056

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1875 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab446 lab990) : False:=by
  exact c.finish lab446 lab990 h 1219767446077951 32 292385756633959201229112291971352985859278865430257796984849448232139110916642088161925694026033273819279174942098924039569408 146192878316980102648264561387196819297813710510297561968832116927506152511290377083927645296904881135400588280909801037754641 [9318442223549794,11858212643501150]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1876 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab246 lab865) : False:=by
  exact c.finish lab246 lab865 h 1219767446077951 33 544610911298467221165285058266209412104038270991775760398897245958706570633951738778363343376728284767417563017641984 272305455649235513118456573612274542287303735876155620639153435687944633000175223657644559795488050833252556752285969 [4723212025807724,5188957152829249,5797519913208746]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1874 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab246 lab990) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1875 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1876 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1878 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab353 lab1627) : False:=by
  exact c.finish lab353 lab1627 h 721835618979967 33 571065930925701564900609945256548800506404034043472259736034078578396701009066578441261121144596237928279638558786961014784 285532965462852927517265671706707238770029926588079697676634098370015047758262918463700297970999886200686100558391500364751 [4392677726574708,5222660806215873,6537618258546604,8938065282522472]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1879 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab71 lab1588) : False:=by
  exact c.finish lab71 lab1588 h 721835618979967 34 1063693186129818791338447379426190258015699748030812032029096183513098770769436989801490905032672431186362427768832 531846593064915280670062956183292157050169568979242182955212118180156989626602718950852198349620441868235839658959 [3072690158946694,3409138296689176,3857974231914230,4486802742347959,5431049194216176]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1877 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab71 lab1627) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1878 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1879 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1873 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab71 lab1630) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1874 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1877 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1869 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab71 FermatRank60Midwindow.lab1076) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1870 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1873 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1882 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab383 lab940) : False:=by
  exact c.finish lab383 lab940 h 1219767446077951 33 1479935214117370619163751592027021379501646034519124554139444022156028843766470842205577418807898826433566131171098624 739967607058691621284963787147835655000776151109869361597501656078905771529583004853964838495256570753731451013444641 [3868833925251827,4150522068944328,4499244880571131]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1883 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab104 lab770) : False:=by
  exact c.finish lab104 lab770 h 1219767446077951 34 2756594147751798143915369346788192874755051051302113671115495305799001536828411449129837413891961474779185152 1378297073875915725125032437878692059749785733142453326206384826481928104645824456146343352344202650611495969 [2814005259970673,2930053255018121,3064322370225973,3221469663527238,3407887029264434]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1881 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab104 lab940) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1882 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1883 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1886 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab431 lab978) : False:=by
  exact c.finish lab431 lab978 h 1219767446077951 33 23678963425877929906620025472432342072026336552305992866231104354496461500263533475289238700926381222937058098737577984 11839481712939083261440188284437092998970949627926512008601669117962583714765797222740306833644083812225940247618211521 [3302417982156054,3488555999863211,3711231990613342]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1887 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab230 lab855) : False:=by
  exact c.finish lab230 lab855 h 1219767446077951 34 44105506364028770302645909548611085996080816820833818737847924892784024589254583186077398622271383596466962432 22052753182014683864655061351860923301656300490837608378273728523009982860168142982150753506362030862658653889 [2510077480977585,2593204036549295,2687778767745581,2796341530121278,2922243489767935]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1885 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab230 lab978) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1886 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1887 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1889 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab322 lab1619) : False:=by
  exact c.finish lab322 lab1619 h 721835618979967 34 46247975441167831848867237250844418109426438578722642316857625692375901367702213818924294337746838326048941599096832 23123987720584241305064607774471303458799845529264423945132196610047649980485106626542814301830552493158215554406431 [2416294971553126,2601339359798838,2831754208031327,3126557340636693,3517121750228929]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1890 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab106 lab1581) : False:=by
  exact c.finish FermatRank60Midwindow.lab106 lab1581 h 721835618979967 35 86143567117243691997355292087131027336095345353191052222359228306218798025887857785307419184123796086849536 43071783558622605089338097057964807379036124022997076269074259160956447113549608422655968616025712450050079 [1985945161881060,2093790325350194,2221752997393619,2376041312985644,2565710678208553,2804507494075121]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1888 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab106 lab1619) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1889 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1890 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1884 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab106 lab1629) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1885 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1888 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1880 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab106 lab1631) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1881 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1884 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1868 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab106 FermatRank60Midwindow.lab1076) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1869 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1880 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1894 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab203 lab830) : False:=by
  exact c.finish lab203 lab830 h 1219767446077951 33 129845359634987645427056564871361115480432098148292484378551780214001314791191038794127307743246146385054007296 64922679817494494721049266364398441992470865108967016300066315118340842793672520885482223110990534066150425359 [3188131631087140,3357443396090740,3558623575210417]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1895 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab117 lab1249) : False:=by
  exact c.finish lab117 lab1249 h 281474439839743 34 1014416872148340979898879413057508714690875766783535034207435782921885271806179990579119591744110518633234432 507208436074178188361094282237252872019507971516855830794751666714674054622029620866944896704386421302528271 [2240083747180769,2838640448430914,3964044601032541,6858645916409052,31019866640576493]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1893 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab117 lab1268) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1894 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1895 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1898 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab269 lab883) : False:=by
  exact c.finish lab269 lab883 h 1219767446077951 33 2077525754159802326832905037941777847686913570372679750056828483424021036659056620706036923891938342160864116736 1038762877079913435222225179270961222534328030293831937211188662342659417748625702988861958555918697178747258479 [2793327695913007,2910668512775178,3046919758917601]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1899 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab172 lab1597) : False:=by
  exact c.finish lab172 lab1597 h 721835618979967 34 4057667488593363919595517652230034858763503067134140136829743131687541087224719962316478366976442074532937728 2028833744296714202668597231460651746677514263382853458075329574461156066970257842062348904155158536344763569 [2139398431727858,2274770031555849,2438726244747799,2641389530313050,2898301482806487]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1897 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab172 lab1607) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1898 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1899 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1900 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab62 lab1903) : False:=by
  exact c.finish lab62 lab1903 h 245191092879871 35 31700527254635655621839981658047147334089867711985469818982368216308914743943124705597487242003453707288576 15850263627318156219376443645128760985778287984365996923039387091008031078726379015058411629195919595779761 [1689235511619172,2043148872333972,2626859679824447,3771771486202640,7036458279840482,91694351118807043]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1896 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab62 lab1907) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1897 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1900 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1892 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab62 FermatRank60Midwindow.lab1398) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1893 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1896 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1903 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab186 lab815) : False:=by
  exact c.finish lab186 lab815 h 1219767446077951 34 10515572157866661620770909678604861735363201337059454616987210486598974368394513889808034568374486827008 5257786078933419717012899418666490548531054580299944677641815186298811452638029185921235716502512368479 [2010701922026798,2051002920568106,2095631385262498,2145323877701813]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1904 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab84 lab1236) : False:=by
  exact c.finish lab84 lab1236 h 281474439839743 35 82152907483333293912272731864100482307525010445776989195212581926554487253082139764125270065425678336 41076453741667539819884494091598689410095208042439615764356475166259352464095513697817828608626483551 [1610185074679505,1869784749224650,2255455511854750,2888485406402721,4119190822811773,7550913043678527]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1902 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab84 lab1259) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1903 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1904 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n1902
