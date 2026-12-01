import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets01
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets10
import FermatRank60Sets14
import FermatRank62Sets04
import FermatRank62Sets06
import FermatRank62Sets08
import FermatRank62Sets09
import FermatRank62Sets11
import FermatRank62Sets17
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank62Sets21
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank66Extra674
import FermatRank66Tree151

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4925 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab677 FermatRank62Midwindow.lab1407) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4927 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab906 FermatRank62Midwindow.lab906) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4928 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab328 FermatRank62Midwindow.lab328) : False:=by
  exact _c.completeState row4928 (by simpa only [same4928] using h) (close4928)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4926 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab328 FermatRank62Midwindow.lab906) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4927 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4928 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4924 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab328 FermatRank62Midwindow.lab1407) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n4925 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4926 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4922 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab328 FermatRank60Midwindow.lab1131) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n4923 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4924 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4932 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1583 FermatRank62Midwindow.lab1583) : False:=by
  exact _c.completeState row4932 (by simpa only [same4932] using h) (close4932)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4933 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab493 FermatRank64Midwindow.lab493) : False:=by
  exact _c.completeState row4933 (by simpa only [same4933] using h) (close4933)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4931 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab493 FermatRank62Midwindow.lab1583) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4932 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4933 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4935 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab701 FermatRank64Midwindow.lab701) : False:=by
  exact _c.completeState row4935 (by simpa only [same4935] using h) (close4935)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4936 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab523 FermatRank62Midwindow.lab523) : False:=by
  exact _c.finish FermatRank62Midwindow.lab523 FermatRank62Midwindow.lab523 h 3000000000000001 37 203410058124008631270196695792596676885072274669831996145773429629653670090695443316156099254544040877862572251268218957661732864 101705029062004578334137375264462708962771129820741002373318935932804726417890239792752235211965508696780433127277955441594088149 [14324704381206847,16002723997562798,18264519263587530,21478879797155815,26408091374805727,34923682542512342,53177771870649489,120184120607530317]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4934 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab523 FermatRank64Midwindow.lab701) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4935 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4936 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4930 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab523 FermatRank62Midwindow.lab1583) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4931 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4934 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4939 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1394 FermatRank62Midwindow.lab1394) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1394 FermatRank62Midwindow.lab1394 h 3000000000000001 36 248112967104489780297286280369348967102616340155976621142874643717578713417544932148495386922418688885200244768431048931086694231643192744214528 124056483552245154252132944815614902323564285270639544228628444572828948958965138891945885330287233090193503960788741817023778546287827642312387 [16910164311666417,19492484966161602,23252148840504452,29232070479581143,40223047829138736,67066114273345349,232743768065476018]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4940 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab663 FermatRank62Midwindow.lab663) : False:=by
  exact _c.finish FermatRank62Midwindow.lab663 FermatRank62Midwindow.lab663 h 3000000000000001 37 203410058124008631270196695792596676885072274669831996145773429629653670090695443316156099254544040877862572251268218957661732864 101705029062004615535312969018212116701814021491451116690441940664558700841260296762067221080261008326472485723915511910094738237 [12547793872199307,13764666039462750,15337027772924638,17447300641299959,20428475691367346,24959852613624226,32675414937444640,48749400287137978]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4938 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab663 FermatRank62Midwindow.lab1394) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4939 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4940 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4942 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab735 FermatRank62Midwindow.lab735) : False:=by
  exact _c.finish FermatRank62Midwindow.lab735 FermatRank62Midwindow.lab735 h 3000000000000001 37 1938382555503826408572549065385538805489190157468567352678708154043583698574569782410120210331396006915626912253367569774114798684712443314176 969191277751916255764555783221294389620730369924606224026153090116562675575662709144518616601313901913473557719534977730065571152360656771957 [11751706540780312,12787971079077250,14102597943987785,15825149649495502,18180360150644370,21595178816869895,26992224402042581,36803242863087852]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4943 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab135 FermatRank60Midwindow.lab135) : False:=by
  exact _c.finish FermatRank60Midwindow.lab135 FermatRank60Midwindow.lab135 h 3000000000000001 38 1589141079093817431798411685879661538164627145858062469888854918981669297583558150907469525426125319358301345713032960606732288 794570539546911868999276814705982703064846602110414386764216183429693908933141538562811669371937123721419342575508133832391307 [9575871308606181,10178889961309173,10903670029019897,11791232000110293,12903353298400774,14337598819179208,16257624015429080,18960546569711536,23047836149691967]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4941 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab135 FermatRank62Midwindow.lab735) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4942 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4943 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4937 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab135 FermatRank62Midwindow.lab1394) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n4938 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4941 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4929 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab135 FermatRank62Midwindow.lab1697) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n4930 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4937 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4921 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab135 FermatRank60Midwindow.lab1131) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4922 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4929 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4919 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab135 FermatRank60Midwindow.lab1133) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n4920 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4921 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4917 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab135 FermatRank60Midwindow.lab1135) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n4918 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4919 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4915 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab135 FermatRank60Midwindow.lab1140) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n4916 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4917 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4913 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab135 FermatRank60Midwindow.lab1142) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103582970397343∈X
  · exact n4914 _c _card _cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4915 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4946 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab261 FermatRank60Midwindow.lab852) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4948 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab319 FermatRank60Midwindow.lab1128) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4950 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab386 FermatRank60Midwindow.lab872) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4953 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab553 FermatRank62Midwindow.lab1621) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4955 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab678 FermatRank62Midwindow.lab1408) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4957 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab910 FermatRank62Midwindow.lab1843) : False:=by
  exact upper_fail h _c.high (by decide +kernel)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n4957
