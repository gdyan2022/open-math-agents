import FermatMiddleWindowImpossible
import FermatMiddleWideStates

/-! Exact prefix 5 of seven. The potential ordinary factors form
a 1362-bit multiple for each new prime's shift. -/
namespace FermatMiddleWindowMask
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual
def all4 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,200613794127871,4503668346847231,4503805788946447,5338919226834943,9007474134745087,18014948269490173,19516279137247231,25678565648367487,26517343723323391,36029827816357873,53033873918916607,144119586155921407,251078552525471743,251481548488814737,288234774198222847,576469548396445567,848567947068088447]
private def m4 : ℕ := 71028006625385671314258688759636705359480804812097996973811852607680747000663581623426191695194061514753695956544513314782717527580435089858131658176924759141291193615324096755275222616641193371425623010841916974226588241085016051352327641110855164454588049526833766359255574842465269380725147122934103911412461952309520191097282248418099683324774568791563158713163562552863000717829849493092399782490756087808
private theorem m4_ok : mask old4 all4=m4:=by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem scan4 : FermatSource8039Window.w.pool.all (fun p=>
    decide (p≤3000000000000000) || decide (¬p+1∣m4) || all4.contains p)=true := by
  decide +kernel
theorem off4 {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n))
    (old:selected n FermatRank56Midwindow.w.pool.toFinset=old4.toFinset) : False := by
  apply impossible h bad old4 all4 old (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p pm gt dv
  have cl:=List.all_eq_true.mp scan4 p pm
  rw [m4_ok] at dv
  simpa [show ¬p≤3000000000000000 by omega,dv] using cl

end FermatMiddleWindowMask
#print axioms FermatMiddleWindowMask.off4
