import BinaryChildSieveSets12
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Sets01
import FermatRank60Sets14
import FermatRank60Sets19
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank62Sets16
import FermatRank62Sets21
import FermatRank62Sets24
import FermatRank62Tree119

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3860 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank60Midwindow.lab1168) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n3861 c (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3874 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3898 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab201 lab828) : False:=by
  exact c.finish lab201 lab828 h 1219767446077951 33 47360094758683962577534070190181181972164724643768741783167568414857068585859482017382071179930130224177281430752067584 23680047379342166249869600840523672450409587294240927169904163796500225036076510984335336388031489002675119601994344457 [4224896763039806,4577304955661985,5023346461705413,5606055182728046]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3900 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab389 lab945) : False:=by
  exact c.finish lab389 lab945 h 1219767446077951 33 198642634886727178974801460734957692270578393232257808736106864872708662197944768863433690678265664919787668214129120075841536 99321317443364491844929920232829158933516710886437713847698802783701781119530684011153638257218008330320305556392209339273737 [3632267000169714,3871557782993320,4163544910044286,4527789318555920]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3901 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab112 lab1199) : False:=by
  exact c.finish lab112 lab1199 h 828652498124287 34 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151111566844966311886020867449615396536150082695829383362994470145917293699314137643663288538167762836673033 [2690308538200404,2886841791681304,3129768404300322,3437714079712013,3840815239127092]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3899 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab112 lab1247) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3900 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3901 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3897 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab112 lab1266) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n3898 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3899 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3904 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab267 lab881) : False:=by
  exact c.finish lab267 lab881 h 1219767446077951 33 757761516138943401240545123042898911554635594300299868530681094637713097373751712278113138878882083586836502892033081344 378880758069475214291470950621145088080973235304013274268556196317739691957261401682704996388251887431798863665348322217 [3558404958900228,3785195096066196,4060694971358740,4402485305350397]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3905 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab166 lab1727) : False:=by
  exact c.finish lab166 lab1727 h 721835618979967 34 1480002961208873830547939693443161936630147645117773180723986512964283393308108813043189724372816569505540044711002112 740001480604446795973236497604552352654018647819177136567277144642443891336718472621605275555992619926303323566751287 [2546383576865944,2757603487453364,3024130005650144,3370958043920477,3840815239127090]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3903 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab166 lab1732) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3904 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3905 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3908 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab437 lab983) : False:=by
  exact c.finish lab437 lab983 h 1219767446077951 33 3178282158187634863596823371759323076329254291716124939777709837963338595167116301814939050852250638716602691426065921213464576 1589141079093834194394563437261311853554963548962180974170278457890701285827731501803591104598679661290409674012636618856041897 [3128492456379875,3289344159207470,3479801291893048,3708865780670615]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3909 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab237 lab1217) : False:=by
  exact c.finish lab237 lab1217 h 828652498124287 34 5920011844835495322191758773772647746520590580471092722895946051857133573232435252172758897491266278022160178844008448 2960005922417789399937877686859474246499291155942869552143879308082338742082994198962057694474107288471031431797378473 [2411188153382499,2559299464206597,2737997205718591,2957846915756269,3234913599000204]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3907 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab237 lab1282) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3908 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3909 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3910 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab144 lab1981) : False:=by
  exact c.finish FermatRank60Midwindow.lab144 lab1981 h 281474439839743 35 11562523134444326801155778855024702629923028477482602974406144632533464010219600101899919721662629449262031599304704 5781261567222268500349036866422386207247144589135699070940700079441508404091799828744426663827087391061716484789303 [1925257806403036,2324521997555508,2979968491859746,4254627695383868,7811512378703120,72153330129691730]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3906 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab144 lab1986) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3907 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3910 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3902 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab144 lab1993) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n3903 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3906 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3896 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab144 FermatRank60Midwindow.lab1529) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n3897 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3902 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3914 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab208 lab833) : False:=by
  exact c.finish lab208 lab833 h 1219767446077951 33 18274946324746587678708871115943140595258639668921492871539881751269830483629916509881758915859794192396291984567519510790144 9137473162373393495474375375508127957067491657646994062886912945506529221285308510827384836511763735933730525967141116097043 [3025771167294295,3172562995150986,3345328408191999,3551630206195312]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3915 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab122 lab1252) : False:=by
  exact c.finish lab122 lab1252 h 281474439839743 34 142773018162082716239913055593305785900458122413449163058905326181795550653358722733451241530154642128096031129433746178048 71386509081042481274204507353456717731481887962060909866758499003088979494921455216703291726939585939912269455950536040467 [2161004432936643,2709203014114949,3708861963035689,6108057736233172,19703881683382382]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3913 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab122 lab1271) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n3914 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3915 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3917 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab178 lab1734) : False:=by
  exact c.finish lab178 lab1734 h 245191092879871 34 571092072648330864959652222373223143601832489653796652235621304727182202613434890933804966120618568512384124517734984712192 285546036324170129066331528760604016074588021626899669055289664422423941604297229813869186686299525628509455501124647575213 [2067153500488669,2667898359033072,3859683504124341,7359253695494382,223994134668529146]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3918 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab66 lab1988) : False:=by
  exact c.finish lab66 lab1988 h 245191092879871 35 4461656817565084882497282987290805809389316325420286345590791443181110957917460085420351297817332566503000972794804568064 2230828408782589901793557247636249912536550457978494175042601181296081553158443319067589515446990821642060253391983489197 [1645134805046732,1977157926328018,2515637134337539,3540019758986171,6248682248570211,33990697996472751]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3916 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab66 lab1995) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n3917 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3918 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3912 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab66 FermatRank60Midwindow.lab1532) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n3913 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3916 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3921 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab195 lab822) : False:=by
  exact c.finish lab195 lab822 h 1219767446077951 34 1480002961208873830547939693443161936630147645117773180723986512964283393308108813043189724372816569505540044711002112 740001480604449839354186272599815113328213515739414986047221090365897605973962314133743265925526769078425772948309283 [1946757519237159,1982564258589315,2022080932832323,2065915622905178,2114816980793112]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3922 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab89 lab1242) : False:=by
  exact c.finish lab89 lab1242 h 281474439839743 35 11562523134444326801155778855024702629923028477482602974406144632533464010219600101899919721662629449262031599304704 5781261567222292276762706983687647982163998609393286267934120572253356764681136839819779230105158870030876107445027 [1570066301537628,1814365656500926,2172966654826785,2750584509450059,3836077996698092,6624783379319879]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3920 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab89 lab1262) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n3921 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3922 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3924 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab156 lab1731) : False:=by
  exact c.finish lab156 lab1731 h 245191092879871 35 46250092537777307204623115420098810519692113909930411897624578530133856040878400407599678886650517797048126397218816 23125046268889185625593679499299716125900683964329694281176352135538522558564867612798627532355644940273109707313053 [1521318044923156,1796288748037486,2222302582834960,2970937335566815,4632009379158089,11476188773982550]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3925 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s494 lab1985) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s494 lab1985 h 245191092879871 36 361328847951385212536118089219521957185094639921331342950192019766670750319362503184372491301957170289438487478272 180664423975697634787704581374411406388685122218973610553603012918424202403862153582667113929026043425201318560157 [1293406354472114,1473372258928273,1727942829660384,2115638852795408,2777856444982535,4165982313779916,8921215138223576]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3923 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s494 lab1991) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n3924 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3925 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3919 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s494 lab1997) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n3920 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3923 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3911 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s494 FermatRank60Midwindow.lab1532) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n3912 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3919 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3895 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s494 FermatRank60Midwindow.lab1535) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n3896 c (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3911 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n3895
