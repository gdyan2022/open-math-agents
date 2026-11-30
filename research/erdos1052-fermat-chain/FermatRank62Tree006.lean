import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets17
import FermatRank62Sets05
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets08
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets17
import FermatRank62Sets22
import FermatRank62Sets23
import FermatRank62Tree005

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n244 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab584 lab584) : False:=by
  exact c.finish lab584 lab584 h 3000000000000001 33 97860323430708949706251643746312443416803530482689880355111376047613361458812251540116850084870290907967810174976 48930161715354513116460321405415360420121161101695397534445933130611424033489960068898939902148399587390377415183 [42199545798248121,71322605665129835,268788602104735058]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n242 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab584 lab1164) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n243 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n244 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n246 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1085 lab1085) : False:=by
  exact c.finish lab1085 lab1085 h 3000000000000001 33 9666965296111457668681769174678531006525354525516577327323552173078700778540842452313818676521367068367892950986466000896 4833482648055734484467216288233226095182964925438383593424614798666603270791481179253007269307863794958375770722432003753 [28230329380586157,38294817494781726,61717472719068848,177561502458980687]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n247 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab511 lab511) : False:=by
  exact c.finish lab511 lab511 h 3000000000000001 34 7925252741573551034883601676648849086129179612123076383692350257080983526511385207484216771618577368219648 3962626370786783398249518241001062016192462919865599459815532292189508649243797567733910489283083997314903 [17095874108086239,19934149476494748,24203601644360773,31351641648870423,45770038714204226]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n245 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab511 lab1085) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n246 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n247 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n241 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab511 lab1164) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n242 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n245 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n250 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1146 lab1146) : False:=by
  exact c.finish lab1146 lab1146 h 3000000000000001 33 932553412370611105348497201353461946545675808202191026398331388754566924123076648492462729700330520936755670189071838828560384 466276706185306299569026071739131446215110699309457571671969838013376465853931116354860477869634072471814412138400874744608399 [20601471275799977,25226764770475960,33149383605902465,49848183766164970]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n251 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab574 lab574) : False:=by
  exact c.finish lab574 lab574 h 3000000000000001 34 764533776802413669580090966768065964193777581896014690274307625371979386396970715157162891288049147718498516992 382266888401207760508853197906796596525234694461356367436627463342978837343788705281674491011315499744031828849 [14039980712641153,15802157637216787,18233731670082490,21805560196403338,27565360765394436]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n249 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab574 lab1146) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n250 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n251 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n253 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1004 lab1004) : False:=by
  exact c.finish lab1004 lab1004 h 3000000000000001 34 75523166375870763036576321677176023488479332230598260369715251352177349832350331658701708410323180221624163679581765632 37761583187935487575937170808358131674680235453119825381868483250656785418525437458511959863698326658154119147195801559 [12105622181660054,13331830366590955,14939687875549175,17140212466650253,20335136337158213]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n254 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab482 FermatRank60Midwindow.lab482) : False:=by
  exact c.finish FermatRank60Midwindow.lab482 FermatRank60Midwindow.lab482 h 3000000000000001 35 61916037043543367460028138098819133485384215719711534247596486383445183800870196933470443528270135689216 30958018521771796059350265307650880808704204131711614777426541655007908015587354854516186166058686100009 [9646016659164642,10318328241390210,11141970650221050,12174518257891150,13506993034256701,15292280660699697]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n252 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab482 lab1004) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n253 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n254 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n248 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab482 lab1146) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n249 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n252 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n240 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab482 lab1164) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n241 c (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n248 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n226 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab482 FermatRank60Midwindow.lab774) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:562956395855863∈X
  · exact n227 c (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n240 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n259 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab687 lab1417) : False:=by
  exact c.finish lab687 lab1417 h 1321362529737914 32 195720646861417899412503287492624886833607060965379760710222752095226722917624503080233700169740581815935620349952 97860323430709023766413959775581993852728267302018055903183636035966614478501990859887317128564180861105025554663 [42283600951613274,291316717959919580109400662768820]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n260 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab586 lab1855) : False:=by
  exact c.finish lab586 lab1855 h 1219767446077951 33 1529067553604827339160181933536131928387555163792029380548615250743958772793941430314325782576098295436997033984 764533776802415027679817310864551330608889475071099696938025861654135131773761824203515070070059527993470020593 [18577144332688986,33453628634670624,226741533534426733]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n258 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab586 FermatRank60Midwindow.lab1366) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n259 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n260 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n262 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab683 lab1413) : False:=by
  exact c.finish lab683 lab1413 h 1219767446077951 33 15850505483147102069767203353297698172258359224246152767384700514161967053022770414968433543237154736439296 7925252741573566596748124503098184359766134283231800412938101734782178776277516906806777242425565818377583 [16806041466837437,27978113112460645,95701821610068993]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n264 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1087 lab1851) : False:=by
  exact c.finish lab1087 lab1851 h 2887385612654527 33 151046332751741526073152643354352046976958664461196520739430502704354699664700663317403416820646360443248327359163531264 75523166375870926418331616123007058369179394102999427599958361495594777269837770568969527189524335129053213110471263063 [15254239899138023,17611458133555239,21078902109601096,26682539472344827]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n265 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab514 lab1834) : False:=by
  exact c.finish lab514 lab1834 h 2887385612654527 34 123832074087086734920056276197638266970768431439423068495192972766890367601740393866940887056540271378432 61916037043543552165557919544730703513748383012182165907529679621353766817673885593897896282759459884713 [11397305007442973,12515040319516394,13970790002951902,15945196507470735,18775521762650931]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n263 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab514 lab1851) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n264 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n265 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n261 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab514 lab1875) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n262 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n263 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n257 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab514 FermatRank60Midwindow.lab1366) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n258 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n261 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n268 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab684 lab1414) : False:=by
  exact c.finish lab684 lab1414 h 1219767446077951 33 1529067553604827339160181933536131928387555163792029380548615250743958772793941430314325782576098295436997033984 764533776802415501748122934600680917956761120945029902671806598891528387101281807974601393676406002398341595289 [13770360684321048,20296545408763692,40962238421856696]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n269 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab576 lab1852) : False:=by
  exact c.finish lab576 lab1852 h 1219767446077951 34 11945840262537713587188921355751030690527774717125229535536056646437177912452667424330670176375767933101539328 5972920131268877197287743630623250326521799346585369158205126304696721261649135042258370198396327819077736079 [9953064949903664,12710861817391619,18014200565028248,32408202739825485,219427290516633782]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n267 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab576 lab1877) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n268 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n269 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n271 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab680 lab1410) : False:=by
  exact c.finish lab680 lab1410 h 1219767446077951 34 123832074087086734920056276197638266970768431439423068495192972766890367601740393866940887056540271378432 61916037043543590558146530780112174152080356310534875302503093570368601482910971486992622837021782956049 [9435961516157462,11855969396645688,16296767482991016,27103797077688079,92614666074161733]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n272 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab467 lab1847) : False:=by
  exact c.finish lab467 lab1847 h 1219767446077951 35 967438078805365116562939657794048960709128370620492722618695099741330996888596827085475680129220870144 483719039402684794426638497222592354451275385033139622545007540471512530256192148234310029052280340439 [7571139215964346,8940334322719364,11062090154281607,14791990205222392,23073982010969262,57287313629548596]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n270 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab467 lab1872) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n271 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n272 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n266 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab467 lab1877) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n267 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n270 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n256 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab467 FermatRank60Midwindow.lab1366) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n257 c (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n266 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n256
