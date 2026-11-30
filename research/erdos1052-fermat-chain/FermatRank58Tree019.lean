import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets12
import BinaryRank56Sets17
import FermatRank58Clash00
import FermatRank58Context
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Tree018

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n350 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set387 FermatRank56Midwindow.set387) : False:=by
  exact c.finish FermatRank56Midwindow.set387 FermatRank56Midwindow.set387 h 3000000000000001 33 26613134605176795290649600531359785278418195880621055419048865271141210124552409310836979400704 13306567302588408233170444349385225157149889311009959732683621358888672100565152402677875028413 [41473661002112159,69211278269401940,240274580615857880]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n348 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set387 FermatRank56Midwindow.set514) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n349 c (admitChoice h (req 1899534375366751 hp) (kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n350 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n346 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set387 FermatRank56Midwindow.set515) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n347 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n348 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n353 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab31 lab37) : False:=by
  exact c.finish lab31 lab37 h 7040154915719975 32 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133357673391441035961840115005791696487269021281731736647801421236756529111044854842659598101419 [225284957303039223,5966245418850131642267954605853250]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n354 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set396 lab64) : False:=by
  exact c.finish FermatRank56Midwindow.set396 lab64 h 1219767446077951 33 6976473557939465824672048881692779552025659540929525951771145737638041386890666786380049128018149376 3488236778969744202709028506713845457900838502511335282013323760725674511298228451053223211175770971 [10195572251204429,13240261242536761,19410881793789249]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n352 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set396 FermatRank56Midwindow.set698) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n353 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n354 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n356 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab30 lab36) : False:=by
  exact c.finish lab30 lab36 h 1219767446077951 33 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120584059731785543588831810927332978084981408719385506652072660222706469146373093190571 [8931561220430250,11130688837977628,15084380269366623]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n357 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set380 lab63) : False:=by
  exact c.finish FermatRank56Midwindow.set380 lab63 h 1219767446077951 34 12994694631433982075512500259453020155477634707334499716332453745674419006129106108807118848 6497347315717035150973471448736295585299288409915545097838208631959049330507152509039278939 [5007791828604557,5528016729488069,6213878444392485,7159461839031840]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n355 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set693) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n356 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n357 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n351 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set698) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n352 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n355 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n345 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set699) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n346 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n351 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n360 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab26 lab48) : False:=by
  exact c.finish lab26 lab48 h 1219767446077951 33 6497347315716991037756250129726510077738817353667249858166226872837209503064553054403559424 3248673657858513273506770510773606331767433164626940266697369170047490288288023280052083137 [6038213068276677,6888587345710654,8103439148315861]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n361 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set384 lab51) : False:=by
  exact c.finish FermatRank56Midwindow.set384 lab51 h 1219767446077951 34 793133217250609257538604752163880624723976727742584211201931991313135925667059699023872 396566608625308772848774515631292613984503464416410290474106467808116933128748206898627 [3253621168201008,3426767533748860,3632137842300422,3879650772903821]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n359 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set384 FermatRank56Midwindow.set516) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n360 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n361 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n363 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab24 lab57) : False:=by
  exact c.finish lab24 lab57 h 281474439839743 34 3172532869002437030154419008655522498895906910970336844807727965252543702668238796095488 1586266434501236691988343857542016633738552195963366395069753829000522908224304058150711 [2967119021180225,4173936031634510,7350431354008658,38712954326066115]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n365 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab27 lab65) : False:=by
  exact c.finish lab27 lab65 h 323137607512171 34 49570826078163078596162797010242539045248545483911513200120749457070995354191231188992 24785413039081827218206151046638282653022554539186296124160806367398073930348737107749 [2926867456913823,3872394836541153,5896224826279305,13290206497939381]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n365
