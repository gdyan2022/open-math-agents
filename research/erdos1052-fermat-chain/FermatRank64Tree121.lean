import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets14
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets06
import FermatRank62Sets08
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets17
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank64Tree120

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3929 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab558 FermatRank62Midwindow.lab1563) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n3930 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3931 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3925 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab558 FermatRank62Midwindow.lab1626) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3926 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3929 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3934 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1381 FermatRank62Midwindow.lab1381) : False:=by
  exact c.finish FermatRank62Midwindow.lab1381 FermatRank62Midwindow.lab1381 h 3000000000000001 33 2254810201917386722937543825812187217574017139124908044511953997277422790486235123394468885121518580730947363492419563134730489743854285568479389024256 1127405100958694636473338369323097471920639124684445826982940363624660563017795460069917334171782661844106701998487399139587347561219469644400511015689 [29179792222264692,40121050087030700,66773940167187015,229148208055553306]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3935 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab651 FermatRank62Midwindow.lab651) : False:=by
  exact c.finish FermatRank62Midwindow.lab651 FermatRank62Midwindow.lab651 h 3000000000000001 34 1848557451805684583300796749722998845584545902952308765161958277426857823228262071816416881238266176850125608676556343910801149240803328 924278725902844094685312473323937749452418861469500411894523816482531816150113603268929861802006404905135089766715428276138887224955639 [17429211400717544,20402930577446170,24920539020412608,32605904672855396,48589707398730340]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3933 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab651 FermatRank62Midwindow.lab1381) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3934 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3935 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3938 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1409 FermatRank62Midwindow.lab1409) : False:=by
  exact c.finish FermatRank62Midwindow.lab1409 FermatRank62Midwindow.lab1409 h 3000000000000001 33 35231409404959167545899122278315425274594017798826688195499281207459731101347423803038576330023727823921052554569055673980163902247723212007490453504 17615704702479603695581366492853148498437579917996943936145517588862450409688497106786156615820920929528282484803439542733015922297453883329248381849 [29178788267602906,40119092811305870,66768343950692288,229080121524423663]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3939 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab679 FermatRank62Midwindow.lab679) : False:=by
  exact c.finish FermatRank62Midwindow.lab679 FermatRank62Midwindow.lab679 h 3000000000000001 34 28883710184463821614074949214421856962258529733629824455655598084794653487941594872131513769347909013283212635571192873606267956887552 14441855092231938980019962442432335914371940781518231123775531515974745855356062431440965176592904622450211691072482591244876387549799 [17428863747311957,20402439738168237,24919783875470928,32604570255647200,48586645304608077]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3937 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab679 FermatRank62Midwindow.lab1409) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3938 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3939 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3941 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab915 FermatRank62Midwindow.lab915) : False:=by
  exact c.finish FermatRank62Midwindow.lab915 FermatRank62Midwindow.lab915 h 3000000000000001 34 275245385976243496452336892799339259957765764053333501527338134433279149229276748461238877578310373624383223082570747452970030486310337593808519168 137622692988122044189319571943711382480558374688475188072960122580639048305998730523832029959375724064528516956466881445960841063535900700882404239 [15809980208013465,18159736409978812,21565178265613177,26943862186688231,36710405377549320]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3942 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab350 FermatRank62Midwindow.lab350) : False:=by
  exact c.finish FermatRank62Midwindow.lab350 FermatRank62Midwindow.lab350 h 3000000000000001 35 225653985816123606359960540737670757517644763543983003559809360037458230374543709938527451323030539166275098715399944325048968413184 112826992908062138317752103870875308006637663253434438341857218804192398690227980435485461100303210491074854768240064542533921496689 [11783048894124737,12893266438586312,14324769031515530,16240615009805191,18936670538489731,23011392558982611]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3940 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab350 FermatRank62Midwindow.lab915) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3941 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3942 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3936 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab350 FermatRank62Midwindow.lab1409) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n3937 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3940 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3932 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab350 FermatRank62Midwindow.lab1429) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n3933 c card cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3936 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3924 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab350 FermatRank62Midwindow.lab1741) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n3925 c card cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3932 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3944 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab186 lab737) : False:=by
  exact c.finish lab186 lab737 h 1219767446077951 35 53800102666884328451147208389680566195880118261333228006317462930073316186557700619346487837560305396622442892885194855940096 26900051333442302430834196467212860753217694816814667336299378680294247662894327435971753493850952767896522884694553526361007 [6812344136798536,7874191139507873,9433758878082929,11948113779536040,16680848936141729,28885310127633675]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3945 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab184 lab674) : False:=by
  exact c.finish FermatRank60Midwindow.lab184 lab674 h 980756872896511 36 420313302085033816024587565544379423405313423916665843799355179141197782707482036088644436230939885911112835100665584812032 210156651042518278882871741750625667206606959067695783724621741453861055917812531812125636894456518007564312369586782822001 [5518857548751805,6359625756654148,7582772982698019,9525934328937750,13090041684077526,21754603753421213,74007368113592391]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3943 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab184 FermatRank62Midwindow.lab1723) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n3944 c card cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3945 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3923 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab184 FermatRank62Midwindow.lab1741) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3924 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3943 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3917 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab184 FermatRank62Midwindow.lab1752) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3918 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3923 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3911 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab184 FermatRank60Midwindow.lab1164) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n3912 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3917 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3949 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab937 FermatRank62Midwindow.lab937) : False:=by
  exact c.finish FermatRank62Midwindow.lab937 FermatRank62Midwindow.lab937 h 3000000000000001 34 713307023182526072948590868608300441293111292800489025907766454916825838679191749241462368901392555760055881402642318676634638760134571982848 356653511591264166259980152192510522108059657554171295416230254944955624527587006020072100298277118652597779776051599999583554183258511460449 [10733203259812008,11642647278903498,12794505602100464,14300606343436143,16354059556364913]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3950 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab380 FermatRank62Midwindow.lab380) : False:=by
  exact c.finish FermatRank62Midwindow.lab380 FermatRank62Midwindow.lab380 h 3000000000000001 35 584789359214412558456744533294816503435125909012589020225759587628958108219867352312915612156693152115175679814757200926081024 292394679607207445172232219611056785292463175053319547648961392995047545302524867364098340071930636641741228039948222665258399 [8777278338825946,9304272162585205,9937059296967318,10711050914989369,11679446701836293,12926008991985078]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3948 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab380 FermatRank62Midwindow.lab937) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3949 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3950 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3951 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab101 FermatRank62Midwindow.lab767) : False:=by
  exact c.finish FermatRank62Midwindow.lab101 FermatRank62Midwindow.lab767 h 1219767446077951 36 1089255063262605217204884687987745745918016711273396425369679159725006871334961340414202980989018738484337329519460352 544627531631306715251489385641126289354442330224565364418272555954898062444636017142128644506543499564911559412479391 [4774352742134432,5207976286902468,5762094341735919,6495035169656771,7510017380457161,9008623932936656,11444621447196825]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3947 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab101 FermatRank62Midwindow.lab937) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3948 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3951 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3954 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab428 FermatRank62Midwindow.lab975) : False:=by
  exact c.finish FermatRank62Midwindow.lab428 FermatRank62Midwindow.lab975 h 1219767446077951 35 9356629747430600935307912532717064054962014544201424323612153402063329731517877637006649794507090433842810877036115214817296384 4678314873715325967019348505050434343321348980978556533261275069575809683019561149825048318517890256596225490941255379270398719 [6421376299422521,7342276266492430,8659398808785106,10698549380047633,14277612863829940,22199153206160348]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3955 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab227 FermatRank62Midwindow.lab852) : False:=by
  exact c.finish FermatRank62Midwindow.lab227 FermatRank62Midwindow.lab852 h 1219767446077951 36 17428081012201683475278155007803931934688267380374342805914866555600109941359381446627247695824299815749397272311365632 8714040506100920192458286219346114145251235983508242503877206546166472596056242461605076311512455068439311171103126271 [3998549246351255,4276931576250346,4617301378565953,5042956696344013,5590543272455399,6321211307562585,7345208995603538]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3953 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab227 FermatRank62Midwindow.lab975) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3954 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3955 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3957 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab318 FermatRank62Midwindow.lab1737) : False:=by
  exact c.finish FermatRank62Midwindow.lab318 FermatRank62Midwindow.lab1737 h 721835618979967 36 18274667475450392451773266665463015732347684656643406882054987113404940881870854759778612879896661003599239994211162528940032 9137333737725283295507878779794705306371382863144733693204901480919963924626609837058988256728840075595030285341215209074209 [3777942408073940,4297832660341821,5030863920468131,6141905237464591,8024940195497984,11912943152755616,24653723380469982]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3958 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab86 FermatRank62Midwindow.lab1720) : False:=by
  exact c.finish FermatRank60Midwindow.lab86 FermatRank62Midwindow.lab1720 h 721835618979967 37 34039220726956413037652646499617054559938022227293638292802473741406464729217541887943843155906835577635541547483136 17019610363478429164551857228833330816406194124817764787702353060227781678946177138375417980475323926430142750043681 [2828374907887447,3077880640414626,3394432130246554,3809248060893912,4376490013623222,5199082494673549,6499530623323109,8864676562548027]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3956 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab86 FermatRank62Midwindow.lab1737) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3957 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3958 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3952 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab86 FermatRank62Midwindow.lab1746) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3953 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3956 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n3952
