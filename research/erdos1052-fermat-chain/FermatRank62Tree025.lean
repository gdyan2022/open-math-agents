import BinaryChildSieveClash01
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets18
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets01
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets22
import FermatRank62Tree023
import FermatRank62Tree024

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n828 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank58Midwindow.lab89) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n829 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n832 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n849 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab276 FermatRank60Midwindow.lab1192) : False:=by
  exact c.finish FermatRank60Midwindow.lab276 FermatRank60Midwindow.lab1192 h 1219767446077951 36 28576071722917423234470754222468730843819103083368646393826598637974019898290851823686829981432840978432 14288035861458935373878244734940728174971700832669040900077616456918182858746979997707627072965199933391 [2298788918266113,2358396545480876,2424974980949215,2499822966017277,2584583232305459,2681364466165124,2792919125890684]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n850 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab211 FermatRank60Midwindow.lab1202) : False:=by
  exact c.finish FermatRank60Midwindow.lab211 FermatRank60Midwindow.lab1202 h 1219767446077951 37 3488290005238943265926605740047452495583386606856524217996410966549562975865582498008646237967876096 1744145002619507641049871298852306146682688157565328153115059471718513187055718686224619636733044461 [1792190900626842,1815862126619925,1841575538178214,1869607327179522,1900285840849742,1934004502857764,1971238775989351,2012568722371103]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n848 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab211 FermatRank60Midwindow.lab1222) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n849 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n850 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n853 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab403 FermatRank60Midwindow.lab1246) : False:=by
  exact c.finish lab403 FermatRank60Midwindow.lab1246 h 1219767446077951 36 7491045745732464996377101394894842978322114958686590440263279873353061472217557060468560358652730665450078208 3745522872866300297521542550016791708506207566280692314251565361874117417749028063719880563233879729980058297 [1988792772332883,2025274847081538,2065390677994706,2109711624178907,2158935454844132,2213923355601745,2275750743478198]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n854 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab272 lab1780) : False:=by
  exact c.finish FermatRank60Midwindow.lab272 lab1780 h 1219767446077951 37 13953160020955773063706422960189809982333546427426096871985643866198251903462329992034584951871504384 6976580010478037603790439555333330252994366211925755949231469543155971864361578477642582761503206073 [1708679091060969,1727917710248153,1748732423645144,1771325182141087,1795933978315371,1822841262268281,1852384831115743,1884972084108159]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n852 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab272 FermatRank60Midwindow.lab1246) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n853 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n854 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n856 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab317 FermatRank60Midwindow.lab1269) : False:=by
  exact c.finish FermatRank60Midwindow.lab317 FermatRank60Midwindow.lab1269 h 323137607512171 37 218018125327433954120412858752965780973961662928532763624775685409347685991598906125540389872992256 109009062663719354737766052796097037455893511625978814563304586554727360803886926368028034350337707 [1696334013934346,1923376395803135,2240368718186666,2713970289252677,3498314252271998,5048546509626278,9556689290403278,201147394293017483]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n858 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab301 lab1799) : False:=by
  exact c.finish lab301 lab1799 h 323137607512171 37 914434295133357543503064135118999387002211298667796684602451156415168636745307258357978559405850911309824 457217147566689327128571304816395577409871478922519635872854519562847206093533245156299588031030019746987 [1602693527391983,1800767241985056,2071395449330596,2463381635159014,3081949522671900,4203418417002803,6861147538973905,21074255722430360]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n859 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set376 lab1806) : False:=by
  exact c.finish FermatRank56Midwindow.set376 lab1806 h 323137607512171 38 1703266604120577766565725459007545163859075491629162215818560042260528796809366454105784295882752 851633302060311569819755623042995182708208130958961541147258618571841541198653328419921285082283 [1426487684351202,1571512359497116,1760430593895492,2016723182400448,2384253482663290,2955513633703963,3964854002695761,6229580198803707,15943865217887533]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n857 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank60Midwindow.lab1293) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n858 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n859 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n855 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank60Midwindow.lab1297) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n856 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n857 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n851 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank60Midwindow.lab1304) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n852 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n855 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n847 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank60Midwindow.lab1310) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n848 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n851 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n827 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank58Midwindow.lab89) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n828 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n847 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n807 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank58Midwindow.lab93) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n808 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n827 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n797 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank56Midwindow.set729) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n798 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n807 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n862 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab212 FermatRank60Midwindow.lab1204) : False:=by
  exact c.finish FermatRank60Midwindow.lab212 FermatRank60Midwindow.lab1204 h 1219767446077951 37 99141652156326157192325594020485078090497090967823026400241498914141990708382462377984 49570826078164156191575438438331732708886321038399198691000865394237183721479662147857 [1702049343729324,1720950562834580,1741393736968198,1763575578233892,1787727745057539,1814124963227432,1843095521980540,1875034997020108]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n863 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab7 FermatRank60Midwindow.lab1273) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n861 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab7 FermatRank58Midwindow.lab70) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n862 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n863 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n867 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab225 FermatRank60Midwindow.lab1212) : False:=by
  exact c.finish FermatRank60Midwindow.lab225 FermatRank60Midwindow.lab1212 h 1219767446077951 36 20538540259304863293184730637273991809800211370791956103846157004244237636967636847387229249106608128 10269270129652623095802778259639680598959088155812609900805708611431458375066394930207884234264489597 [1931027680240069,1963744296668505,1999615837740107,2039121774547920,2082843919768013,2131495272475701,2185959201586810]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n869 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab352 FermatRank60Midwindow.lab1280) : False:=by
  exact c.finish lab352 FermatRank60Midwindow.lab1280 h 323137607512171 36 5384055097735214083128618028177553308988266609584886540886646981720601431105244193721477824277802681106432 2692027548867663800101501884292581907638593855514526514445748877547389550591694613088493612930282843756699 [1707461054359409,1945603221799109,2282703019993682,2796618278067667,3675917777517112,5525204407344749,11923710502200486]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n870 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab185 lab1795) : False:=by
  exact c.finish FermatRank60Midwindow.lab185 lab1795 h 323137607512171 37 10028584110988702779875356756481441313379009458394509816331131349728631658675603929388295531790336 5014292055494474925329611408121648367224627781877678616643093716893301200276790901742569344424091 [1501827153742897,1671154034283230,1897292194749218,2214596160195754,2692112969941427,3492164006756315,5108164737330893,10087224319926581]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n868 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab185 FermatRank60Midwindow.lab1280) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n869 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n870 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n866 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab185 FermatRank60Midwindow.lab1286) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n867 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n868 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n872 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab219 FermatRank60Midwindow.lab1208) : False:=by
  exact c.finish FermatRank60Midwindow.lab219 FermatRank60Midwindow.lab1208 h 1219767446077951 37 1663320912823549705665600033209986579901137242538815963690554079446325632784525581927311212544 831660456411795811965865506660432848124524264444694216259292506191958118190015488178184232557 [1468163630198173,1476515880541251,1485449358534583,1495026922181132,1505320832315586,1516414579104051,1528405151509962,1541405880339517]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n873 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab102 FermatRank60Midwindow.lab1277) : False:=by
  exact c.finish FermatRank60Midwindow.lab102 FermatRank60Midwindow.lab1277 h 281474439839743 38 812168414464623879719531266215813759717352169208406232270778359104651187883069131800444928 406084207232324607772127480656132461442183571889801869297875194442289909442588216886556971 [1218132825208286,1338515485940407,1494405719830850,1704230910430289,2001836667962170,2456877666636733,3239206796824116,4900224102219556,10816576433521339]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n871 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab102 FermatRank60Midwindow.lab1283) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n872 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n873 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n865 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab102 FermatRank60Midwindow.lab1286) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n866 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n871 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n876 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab222 FermatRank60Midwindow.lab1223) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n878 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab135 lab1783) : False:=by
  exact c.finish lab135 lab1783 h 281474439839743 37 2448384792721851264618007020625351883149172231053347123127717614679841713543848615573314338816 1224192396360961508692143058254300770969336019461257254742144059586153758635853235719480976759 [1262533028738479,1397871315048066,1576525226358356,1823251565306582,2186113488943075,2772348180053858,3879926889755490,6761141116285180]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n879 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab164 lab1809) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n879
