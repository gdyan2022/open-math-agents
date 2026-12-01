import FermatRankBroadCoverage

/-! Jump to the first binary exponent which can reach the certified lower
endpoint before listing an interval of shifted integers. -/
namespace FermatRankNarrowCoverage
open FermatNextOrdinaryCandidates (multiples)
open FermatNextOrdinaryState (fixed)
open FermatFixed8039Phase (y)
open FermatRankBroadCoverage (broad eligible audit)
open FermatOrdinaryRejectTree (Tree)
open FermatRankNodeCertificate (Row covered)
open FermatRankBatchCertificate (Key verify)

private theorem exponent {r cap fuel a p:ℕ} (mem:p∈multiples r cap fuel a) :
    ∃e<fuel,p=a*r^e ∧ p≤cap := by
  induction fuel generalizing a with
  | zero=>simp [multiples] at mem
  | succ k ih=>
    by_cases h:a≤cap
    · rw [multiples,if_pos h] at mem
      rcases List.mem_cons.mp mem with eq|older
      · exact ⟨0,Nat.succ_pos _,by simpa using eq,eq ▸ h⟩
      · obtain ⟨e,lt,pow,lim⟩:=ih older
        exact ⟨e+1,by omega,by rw [pow,pow_succ']; ac_rfl,lim⟩
    · simp [multiples,h] at mem

def nearby (lo cap fuel a:ℕ) : List ℕ :=
  multiples 2 cap fuel (a*2^((lo/a).log2))

private theorem retained {lo cap fuel a p:ℕ} (low:lo≤p) (mem:p∈multiples 2 cap fuel a) :
    p∈nearby lo cap fuel a := by
  obtain ⟨e,lt,eq,stop⟩:=exponent mem
  have dv:lo/a≤2^e:=Nat.div_le_of_le_mul (low.trans_eq eq)
  have small:(lo/a).log2≤e:=by
    by_cases z:lo/a=0
    · simp [z]
    · exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ((Nat.log2_self_le z).trans dv)
  have form : (a*2^((lo/a).log2))*2^(e-(lo/a).log2)=p:=by
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le small,←eq]
  simpa only [nearby,form] using FermatNextOrdinaryCandidates.hit (by decide : 0<(2:ℕ))
    (show e-(lo/a).log2<fuel by omega) (show (a*2^((lo/a).log2))*2^(e-(lo/a).log2)≤cap by rwa [form])

def narrow (xs:List ℕ) (lo hi:ℕ) : List ℕ :=
  let slots:=([223,7933,19423]++xs).filter (FermatNextOrdinaryShape.unspent (fixed++xs))
  let cap:=hi+1
  let fuel:=cap.size+1
  let ds:=FermatOrdinaryPool.products (cap/2) slots
  let shifts:=ds.flatMap fun d=>
    (multiples 65537 cap fuel (2*d)).flatMap fun s=>
      (multiples y cap fuel s).flatMap fun t=>nearby lo cap fuel t
  (shifts.map (·-1)).filter fun p=>decide (lo≤p) && eligible p

theorem narrow_mem {xs:List ℕ} {lo hi p:ℕ} (old:p∈broad xs lo hi) : p∈narrow xs lo hi:=by
  obtain ⟨raw,ok⟩:=List.mem_filter.mp old
  have low:=of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨s,mem,eq⟩:=List.mem_map.mp raw
  obtain ⟨d,ds,dm⟩:=List.mem_flatMap.mp mem
  obtain ⟨v,zs,zm⟩:=List.mem_flatMap.mp dm
  obtain ⟨u,ys,ym⟩:=List.mem_flatMap.mp zm
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s,List.mem_flatMap.mpr ⟨d,ds,
    List.mem_flatMap.mpr ⟨v,zs,List.mem_flatMap.mpr ⟨u,ys,retained (by omega) ym⟩⟩⟩,eq⟩,ok⟩

def check (t:Tree) (xs:List ℕ) (lo hi:ℕ) (cs:List ℕ) : Bool :=
  (narrow xs lo hi).all fun p=>cs.contains p || t.has p

theorem covered_of_check {t:Tree} (ok:audit t=true) {xs cs:List ℕ} {lo hi:ℕ}
    (pass:check t xs lo hi cs=true) : covered xs lo hi cs=true := by
  apply FermatRankBroadCoverage.covered_of_check ok
  exact List.all_eq_true.mpr (fun p hp=>List.all_eq_true.mp pass p (narrow_mem hp))

theorem verified {t:Tree} (ok:audit t=true) {j a:ℕ} {done_:List Key} {rs:List Row}
    (pass:FermatRankMemoCertificate.batchUsing (check t) j a done_ rs=true) :
    verify j a done_ rs=true := FermatRankMemoCertificate.using_valid (fun h=>covered_of_check ok h) pass

end FermatRankNarrowCoverage
#print axioms FermatRankNarrowCoverage.verified
