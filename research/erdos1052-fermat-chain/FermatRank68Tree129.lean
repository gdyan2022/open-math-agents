import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets08
import FermatRank60Sets16
import FermatRank62Sets06
import FermatRank62Sets08
import FermatRank62Sets17
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets10
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Extra0560
import FermatRank68Tree128

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4178 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab382 FermatRank60Midwindow.lab654) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4179 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4180 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4174 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab382 FermatRank60Midwindow.lab714) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4175 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4178 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4185 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1618 FermatRank62Midwindow.lab1618) : False:=by
  exact _c.completeState row4185 (by simpa only [same4185] using h) (close4185)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4186 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab508 FermatRank64Midwindow.lab508) : False:=by
  exact _c.completeState row4186 (by simpa only [same4186] using h) (close4186)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4184 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab508 FermatRank62Midwindow.lab1618) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4185 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4186 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4188 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab716 FermatRank64Midwindow.lab716) : False:=by
  exact _c.completeState row4188 (by simpa only [same4188] using h) (close4188)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4189 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab551 FermatRank62Midwindow.lab551) : False:=by
  exact _c.completeState row4189 (by simpa only [same4189] using h) (close4189)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4187 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab551 FermatRank64Midwindow.lab716) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4188 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4189 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4183 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab551 FermatRank62Midwindow.lab1618) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4184 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4187 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4192 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1379 FermatRank62Midwindow.lab1379) : False:=by
  exact _c.completeState row4192 (by simpa only [same4192] using h) (close4192)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4193 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab649 FermatRank62Midwindow.lab649) : False:=by
  exact _c.finish FermatRank62Midwindow.lab649 FermatRank62Midwindow.lab649 h 3000000000000001 40 30683323374520176625160607313489276839207382870780274443318394361254139790203113719679223229041584805683520339968 15341661687260144334063927371044029326726599315470715455770909727873051801071278347812431619685665566734743164399 [10954127377494806,11753153717276823,12730638219508362,13953883163877557,15528899360740148,17632908244907917,20586202480246574,25033030120599911,32489784230662082,47575809605583878,94263052953144060]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4191 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab649 FermatRank62Midwindow.lab1379) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4192 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4193 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4196 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1406 FermatRank62Midwindow.lab1406) : False:=by
  exact _c.completeState row4196 (by simpa only [same4196] using h) (close4196)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4197 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab676 FermatRank62Midwindow.lab676) : False:=by
  exact _c.finish FermatRank62Midwindow.lab676 FermatRank62Midwindow.lab676 h 3000000000000001 40 479426927726877759768134489273269950612615357355941788176849911894595934221923651869987862953774762588805005312 239713463863439755229076488939085621502881168665335502255968976458767395010379436621066120692298094567916532959 [10954010650972362,11753015895537785,12730472264758234,13953678396550981,15528638715286935,17632562584267648,20585717480039508,25032291232490484,32488500703358981,47572968657223621,94251529377804234]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4195 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab676 FermatRank62Midwindow.lab1406) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4196 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4197 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4199 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab393 FermatRank62Midwindow.lab1815) : False:=by
  exact _c.finish FermatRank64Midwindow.lab393 FermatRank62Midwindow.lab1815 h 2887375299825517 40 4568666868862598112943316666365753933086921164160851720513746778351235220467713689944653219974165250899809998552790632235008 2284333434431307854316737244742697031558839417099253988886038892022481019988651338511085061877728943757534721746149710236999 [10385877059403360,11126807117041830,12030214873630826,13156126146544269,14598287271494571,16511712786402542,19172513093255097,23124841518613032,29610396480713397,42213271774701594,77313431012927088]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4200 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank64Midwindow.lab806) : False:=by
  exact _c.finish FermatRank60Midwindow.lab440 FermatRank64Midwindow.lab806 h 2887375299825517 41 3745522872866232498188550697447421489161057479343295220131639936676530736108778530234280179326365332725039104 1872761436433124997160597052111383640541678262608255923758652872352169882336675628915791592562402319864587449 [8777164697901742,9248817876089391,9802586642171611,10461960459884179,11260332079177382,12246831548532656,13496835201881837,15132193875193950,17363578361500242,20589442200532716,25665240926334470,34822013119190547]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4198 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank62Midwindow.lab1815) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4199 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4200 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4194 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank62Midwindow.lab1819) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n4195 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4198 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4190 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank62Midwindow.lab1823) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n4191 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4194 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4182 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank60Midwindow.lab1324) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n4183 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4190 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4204 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1580 FermatRank62Midwindow.lab1580) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1580 FermatRank62Midwindow.lab1580 h 3000000000000001 39 2178510126525210434409769375975491491836033422546792850739358319450013742669922680828405961978037476968674659038920704 1089255063262611018652446942557540056411740697519712464573420655196747447486666100024323058493709624668935897845484363 [7322473746661393,7611057940814819,7940932723632678,8321642693044163,8765919768108602,9291134847369486,9921622364541259,10692558309647703,11656754710881184,12897296146108446]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4205 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab212 FermatRank66Midwindow.lab212) : False:=by
  exact _c.finish FermatRank66Midwindow.lab212 FermatRank66Midwindow.lab212 h 3000000000000001 40 1089255063262605217204884687987745745918016711273396425369679159725006871334961340414202980989018738484337329519460352 544627531631305886577994726986820675901828494648513301245834096356463714002706763470769665561471938729866158870384537 [6645901080444330,6859658660987699,7100042344571964,7372357459558548,7683419077314185,8042130181248500,8460347571793523,8954217680575767,9546309390549251,10269159905870216,11171461458347961]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4203 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab212 FermatRank62Midwindow.lab1580) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4204 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4205 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4207 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab335 FermatRank66Midwindow.lab335) : False:=by
  exact _c.finish FermatRank66Midwindow.lab335 FermatRank66Midwindow.lab335 h 3000000000000001 40 1786004482682338952154422138904295677738693942710540399614162414873376243643178238980426873839552561152 893002241341174964377317061886371915946866580254461281774530276996047193953844235656398184019134521013 [6508406786036681,6709603525705048,6935280191042263,7190193955388123,7480419979285978,7813841817317296,8200878399454840,8655592373279860,9197435565332209,9854104117162177,10666423894142617]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4208 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab520 FermatRank62Midwindow.lab520) : False:=by
  exact _c.finish FermatRank62Midwindow.lab520 FermatRank62Midwindow.lab520 h 3000000000000001 41 893002241341169476077211069452147838869346971355270199807081207436688121821589119490213436919776280576 446501120670587791470376508190491055876130937791819883110754822233628675522771063186001881882540342887 [5995400362804828,6148886845196043,6318952366409786,6508436495428469,6720866526067743,6960679098822442,7233533428942893,7546763584995921,7910047588331371,8336425131149115,8843895977967321,9458026215290015]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4206 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab520 FermatRank66Midwindow.lab335) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4207 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4208 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4202 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab520 FermatRank62Midwindow.lab1580) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4203 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4206 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4211 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab275 FermatRank66Midwindow.lab275) : False:=by
  exact _c.finish FermatRank66Midwindow.lab275 FermatRank66Midwindow.lab275 h 3000000000000001 40 69712324048806733901112620031215727738753069521497371223659466222400439765437525786508990783297199262997589089245462528 34856162024403589489154390169058305777592563599615534844037102428002623512603029368822815848312285960108908270499661841 [6265189468273575,6445055514323202,6645892972503236,6871596628892011,7127089361731757,7418685336298149,7754618872581035,8145834408028850,8607201420821537,9159447290284127,9832357128891412]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4212 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab109 FermatRank66Midwindow.lab109) : False:=by
  exact _c.finish FermatRank66Midwindow.lab109 FermatRank66Midwindow.lab109 h 3000000000000001 41 57152143445834846468941508444937461687638206166737292787653197275948039796581703647373659962865681956864 28576071722917629105410014412421439343881210600303765277346829291317355605599225167393712069348650833391 [5691036067790376,5821586903874561,5965450467242805,6124772479624003,6302185968598312,6500957932173029,6725192366071971,6980116653034477,7272494180266547,7611233239870699,8008310526935326,8480216735220877]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4210 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab109 FermatRank66Midwindow.lab275) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4211 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4212 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4215 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab300 FermatRank66Midwindow.lab300) : False:=by
  exact _c.finish FermatRank66Midwindow.lab300 FermatRank66Midwindow.lab300 h 3000000000000001 40 1089255063262605217204884687987745745918016711273396425369679159725006871334961340414202980989018738484337329519460352 544627531631306085789229650845660350499912948518479150187083279174005492122608798693091050746846458332608477015918881 [6265151284014059,6445014070050941,6645847745404761,6871546970912360,7127034458595346,7418624149057514,7754550052253210,8145756167525429,8607111336751103,9159341984932787,9832231737682763]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n4215
