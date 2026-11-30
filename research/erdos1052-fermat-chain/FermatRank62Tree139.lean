import BinaryChildSieveClash00
import BinaryChildSieveSets02
import BinaryChildSieveSets03
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets16
import BinaryChildSieveSets18
import BinaryChildSieveSets19
import BinaryChildSieveSets26
import BinaryChildSieveSets29
import BinaryChildSieveSets30
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash08
import BinaryRank56Sets02
import FermatOrdinaryCountContext
import FermatRank62Tree137
import FermatRank62Tree138

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4478 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s239 FermatWindowSuccessorSieve.s775) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4479 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4480 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4481 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s734) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4477 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s775) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4478 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4481 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4459 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s777) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n4460 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4477 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4421 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s778) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n4422 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4459 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4485 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s267 FermatWindowSuccessorSieve.s1191) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s267 FermatWindowSuccessorSieve.s1191 h 5213778052177 34 2756678272970880666921876872755252431337218974940349290860063931570492624924565536905660095075737143059939328 1378339136486295257648125531492308122095359280799664064532997715302269868661820788883532564200433888172480453 [54816007480998,77020514305920,135216342779469,691065157581421]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4487 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s284 FermatWindowSuccessorSieve.s1173) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s284 FermatWindowSuccessorSieve.s1173 h 6269181003031 34 1157121613877610369853249449075630391754456262863253576549079659701738233083085295055829276295168 578560806939174499585215841485299181044267686595537720568392752469588568360524634246409595873869 [53263706106262,68919012071517,100215333454985,193990129623419]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4488 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s226 FermatWindowSuccessorSieve.s1174) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s226 FermatWindowSuccessorSieve.s1174 h 6269181003031 35 578560806938805184926624724537815195877228131431626788274539829850869116541542647527914638147584 289280403469642733628048288009537548742896149154636433308885653597787447948903883436110575054533 [42161926434276,50699173081625,64565116594897,91012141380989,161381868849255]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4486 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s226 FermatWindowSuccessorSieve.s1177) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4487 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4488 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4484 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s226 FermatWindowSuccessorSieve.s1191) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4485 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4486 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4491 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s292 FermatWindowSuccessorSieve.s1179) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s292 FermatWindowSuccessorSieve.s1179 h 6269181003031 34 43073098015170010420654326136800819239644046483442957669688498930788947264446336514150938985558392860311552 21536549007599129396385682633255197097994499692456959603069170678118802397940530890870561982497441738687077 [51843176181942,66490226159090,95011008031423,174852183764793]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4492 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s247 FermatWindowSuccessorSieve.s1184) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s247 FermatWindowSuccessorSieve.s1184 h 6269181003031 35 21536549007585005210327163068400409619822023241721478834844249465394473632223168257075469492779196430155776 10768274503801630047809958849772632977852518751841191267517943725087314945501207853887268824187918917615389 [41291917378702,49410486199332,62428753890818,86699226388023,147913722267708,599147197804705]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4490 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s247 FermatWindowSuccessorSieve.s1189) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4491 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4492 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4493 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s200 FermatWindowSuccessorSieve.s1175) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4489 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s200 FermatWindowSuccessorSieve.s1189) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4490 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4493 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4483 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s200 FermatWindowSuccessorSieve.s1191) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n4484 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4489 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4497 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s297 FermatWindowSuccessorSieve.s1180) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s297 FermatWindowSuccessorSieve.s1180 h 6269181003031 34 1253573013873587847484419594560180164172376182299313727041391418716078957334450491173536941473792 626786506937204987560825420263812134021335708375806135182742388581597003951832899342138490487987 [51842901930982,66489761381891,95010029354001,174848762252546]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4498 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s258 FermatWindowSuccessorSieve.s1185) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s258 FermatWindowSuccessorSieve.s1185 h 6269181003031 35 626786506936793923742209797280090082086188091149656863520695709358039478667225245586768470736896 313393253468662602448317694296652255656630536351703636122207305616243427050699254553638757427259 [41291748371019,49410237082360,62428344159923,86698411453805,147911273800910]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4496 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s258 FermatWindowSuccessorSieve.s1190) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4497 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4498 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4499 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s216 FermatWindowSuccessorSieve.s1176) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4495 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s216 FermatWindowSuccessorSieve.s1190) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4496 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4499 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4500 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s152 FermatWindowSuccessorSieve.s1188) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4494 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s152 FermatWindowSuccessorSieve.s1190) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n4495 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4500 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4482 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s152 FermatWindowSuccessorSieve.s1191) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n4483 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4494 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4420 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s152 FermatWindowSuccessorSieve.s1197) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1567295250757∈X
  · exact n4421 c (admitChoice h (req 1567295250757 hp) (FermatWindowSuccessorSieve.kill1567295250757 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4482 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4418 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s152 FermatWindowSuccessorSieve.s1201) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n4419 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4420 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4501 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s114 FermatWindowSuccessorSieve.s1199) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4417 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s114 FermatWindowSuccessorSieve.s1201) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n4418 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4501 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4504 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s161 FermatWindowSuccessorSieve.s674) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4505 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s120 FermatWindowSuccessorSieve.s1056) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s120 FermatWindowSuccessorSieve.s1056 h 325865498407 38 7840841405730156068745101431774858702649570664114278933878524464973656096768 3920420702984213218205689905522832674197912856670095815550780646958317328983 [1250478506182,1354338195836,1484483091770,1652337371538,1877067110562,2193476116521,2672041355926,3480364991823,5138428402676]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4503 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s120 FermatWindowSuccessorSieve.s1058) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n4504 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4505 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4506 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set95 FermatWindowSuccessorSieve.s1057) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n4506
