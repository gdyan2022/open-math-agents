import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash02
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets12
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets09
import FermatRank62Sets11
import FermatRank62Sets18
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets08
import FermatRank66Extra602
import FermatRank66Extra603
import FermatRank66Sets01
import FermatRank66Sets04
import FermatRank66Tree122

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3986 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab964) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3987 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3988 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3978 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab980) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3979 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3986 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3992 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab334 FermatRank60Midwindow.lab989) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3994 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab739 FermatRank62Midwindow.lab1510) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3996 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1488 FermatRank62Midwindow.lab1488) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3997 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank60Midwindow.lab149) : False:=by
  exact _c.completeState row3997 (by simpa only [same3997] using h) (close3997)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3995 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank62Midwindow.lab1488) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n3996 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3997 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3993 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank62Midwindow.lab1510) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3994 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3995 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3991 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank60Midwindow.lab989) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3992 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3993 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4001 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab914 FermatRank60Midwindow.lab991) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4003 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1502 FermatRank62Midwindow.lab1502) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4004 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab349 FermatRank62Midwindow.lab349) : False:=by
  exact _c.completeState row4004 (by simpa only [same4004] using h) (close4004)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4002 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab349 FermatRank62Midwindow.lab1502) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4003 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4004 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4000 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab349 FermatRank60Midwindow.lab991) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4001 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4002 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4007 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1512 FermatRank62Midwindow.lab1512) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1512 FermatRank62Midwindow.lab1512 h 3000000000000001 36 664318933321653001893862028241437339496902462840535702097943476323807461819790070170035929327264945730619022066371812184000982679552 332159466660827216107024013902414736829511668997136772232101097368286585430376679451721834992303014595700304417946581182176932362157 [16720369210804705,19233631336535894,22874122186805220,28619437269814256,39037283467524728,63734098081681457,195998361621000193]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4008 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab355 FermatRank64Midwindow.lab355) : False:=by
  exact _c.finish FermatRank64Midwindow.lab355 FermatRank64Midwindow.lab355 h 3000000000000001 37 20759966666301656309183188382544916859278201963766740690560733635118983181868439692813622791477029554081844439574119130750030708736 10379983333150857693335587199557556155766001677504036724979251259796308631925768291935697456169411387255541112146496556838450614693 [13001886045577537,14328884876044132,16061866136574446,18420786166329973,21819514049221684,27139934698793603,36654248234405669,58547135102931771]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4006 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab355 FermatRank62Midwindow.lab1512) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4007 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4008 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4010 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab692 FermatRank64Midwindow.lab692) : False:=by
  exact _c.finish FermatRank64Midwindow.lab692 FermatRank64Midwindow.lab692 h 3000000000000001 37 544627531631302608602442343993872872959008355636698212684839579862503435667480670207101490494509369242168664759730176 272313765815652113860339994657381087301106866776413535191209624958786286509251805062552183849536847954577283892391507 [12445798090486657,13638649268416522,15176321259509199,17233593526515582,20127381000381691,24498090725832144,31863798612235077,46907426532965311]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4011 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab183 FermatRank60Midwindow.lab183) : False:=by
  exact _c.finish FermatRank60Midwindow.lab183 FermatRank60Midwindow.lab183 h 3000000000000001 38 17019610363478206518826323249808527279969011113646819146401236870703232364608770943971921577953417788817770773741568 8509805181739134452694550703590070425498511047954301848354268569662454364806855414097219864470066371651826301002843 [10366738685571743,11103655134495479,12004390712593615,13130402881746053,14578284176147603,16509057501761266,19212648954797909,23269149521050550,30032954460045752]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4009 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab183 FermatRank64Midwindow.lab692) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4010 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4011 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4005 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab183 FermatRank62Midwindow.lab1512) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4006 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4009 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3999 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab183 FermatRank60Midwindow.lab991) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4000 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4005 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4013 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab317 FermatRank60Midwindow.lab986) : False:=by
  exact _c.finish FermatRank62Midwindow.lab317 FermatRank60Midwindow.lab986 h 1219767446077951 38 739990189250230826546758134713910162801115065309965234691297893660277983916262715501155696602658854533432048844013568 369995094625117881687034734537406868823252995545000401631772780938950729620334886729967294407847183357461772555262187 [5695890380234625,6323004748169464,7154469105824563,8309608427970089,10023102996607307,12828812765333064,18259563706252761,33237627862198133,265840867858788500]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4014 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab85 FermatRank62Midwindow.lab1509) : False:=by
  exact _c.finish FermatRank60Midwindow.lab85 FermatRank62Midwindow.lab1509 h 1219767446077951 39 1378339136485440333460938436377626215668609487470174645430031965785246312462282768452830047537868571529969664 689169568242727212936013354640301006405155514862282461297736506378096073245908435484102609915780659082959083 [3814480431078646,4040675241518021,4310073513783635,4636360015107789,5039681340816875,5550970438848023,6220280804219988,7134260476301067,8457075070666930,10542067799025157]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4012 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab85 FermatRank60Midwindow.lab986) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4013 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4014 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3998 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab85 FermatRank60Midwindow.lab991) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n3999 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4012 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3990 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab85 FermatRank60Midwindow.lab995) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103582970397343∈X
  · exact n3991 _c _card _cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3998 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4019 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1516 FermatRank62Midwindow.lab1516) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1516 FermatRank62Midwindow.lab1516 h 3000000000000001 36 6567395345078653375384180711630928490708022248697903809364924674081215354804406813885069316108435717361138048447899762688 3283697672539339443836957557022372217234327424438213222024856261363978658777967340035281853312600367760623902699306986313 [9267150651084841,9855390832743139,10565494711031377,11439707286504033,12542350710245120,13976413498097240]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4020 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab158 lab158) : False:=by
  exact _c.finish lab158 lab158 h 3000000000000001 37 205231104533707917980755647238466515334625695271809494042653896065037979837637712933908416128388616167535564013996867584 102615552266854428699489782508612237367669122166710993276774738987147795681193788393178116122946933846938263142223450337 [8083248413128338,8482494979264593,8949802073888450,9504195006853310,10172518696909473,10993915177794555,12027775584222779,13368779360952414]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4018 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab158 FermatRank62Midwindow.lab1516) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4019 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4020 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4022 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab331 lab331) : False:=by
  exact _c.finish lab331 lab331 h 3000000000000001 37 5384137251896251302581790767100102404955505810430369708711062366348618408055792064268867373194799107538944 2692068625948138316175126243808776768586747040099402442571883281399738049009693245557339833389978970145463 [7864780865297761,8235754387090440,8667977243067491,9177983120148459,9788844925345801,10533762420706322,11462302926542185]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4023 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab162 FermatRank62Midwindow.lab162) : False:=by
  exact _c.finish FermatRank62Midwindow.lab162 FermatRank62Midwindow.lab162 h 3000000000000001 38 168254289121757853205680961471878200154859556575949053397220698948394325251743502008402105412337472110592 84127144560879380653535390308562555421508078523559003924904543707749978428782374492617915996483213798687 [7040692876706394,7306675130323565,7610141878146211,7959617755764156,8366424289679351,8845929447794866,9419532826269434,10117946708294613,10986880362888485]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n4023
