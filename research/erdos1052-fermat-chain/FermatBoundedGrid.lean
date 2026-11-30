import BinaryOrdinaryPoolCheck
import FermatTableSlice

/-! Stop enumerating increasing powers as soon as the complete product
exceeds the ordinary-prime window. -/
namespace FermatBoundedGrid
open FermatOrdinaryPool

def scan (limit c:ℕ) (f:ℕ→Bool) : ℕ→ℕ→Bool
  | 0,_ => true
  | t+1,v => if limit<v then true else f v && scan limit c f t (v*c)

theorem checked_at {B c t v i:ℕ} {f:ℕ→Bool} (cp:0<c) (ok:scan B c f t v=true)
    (idx:i<t) (cap:v*c^i≤B) : f (v*c^i)=true:=by
  induction t generalizing i v with
  | zero => omega
  | succ t ih =>
    have le:v≤B:=(Nat.le_mul_of_pos_right v (Nat.pow_pos cp)).trans cap
    obtain ⟨atv,after⟩:=Bool.and_eq_true_iff.mp (show (f v && scan B c f t (v*c))=true by
      simpa only [scan,if_neg (not_lt_of_ge le)] using ok)
    cases i with
    | zero => simpa using atv
    | succ i =>
      have eq:v*c^(i+1)=(v*c)*c^i:=by rw [pow_succ]; ac_rfl
      rw [eq] at cap ⊢
      exact ih after (by omega) cap

def fast (w:Window) (d:ℕ):Bool:=
  scan (w.B+1) 2 (fun u=>scan (w.B+1) 65537
    (fun s=>scan (w.B+1) w.y (candidate w) w.ty s) w.tz u) (w.ti-1) (2*d)

theorem sound {w:Window} {d:ℕ} (yp:0<w.y) (pass:fast w d=true) : valid w d=true:=by
  apply List.all_eq_true.mpr
  intro i hi
  by_cases zi:i=0
  · simp [zi]
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  have prodEq:((2*d)*2^(i-1)*65537^a)*w.y^b=2^i*65537^a*w.y^b*d:=by
    have eq:2^(i-1)*2=2^i:=by rw [←pow_succ,show i-1+1=i by omega]
    calc _=(2^(i-1)*2)*65537^a*w.y^b*d:=by ac_rfl
         _=_:=by rw [eq]
  by_cases cap:w.B+1<2^i*65537^a*w.y^b*d
  · have far:w.B<2^i*65537^a*w.y^b*d-1:=by omega
    simp [candidate,far]
  have le:((2*d)*2^(i-1)*65537^a)*w.y^b≤w.B+1:=prodEq ▸ (not_lt.mp cap)
  have le2:= (Nat.le_mul_of_pos_right _ (Nat.pow_pos yp)).trans le
  have le1:=(Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<65537))).trans le2
  have it:=List.mem_range.mp hi
  have first:=checked_at (i:=i-1) (by decide : 0<2) pass (by omega) le1
  have second:=checked_at (by decide : 0<65537) first (List.mem_range.mp ha) le2
  exact prodEq ▸ checked_at yp second (List.mem_range.mp hb) le

theorem cell {w:Window} {ys:List ℕ} {i:ℕ} (yp:0<w.y) (eq:(w.odds.drop (16*i)).take 16=ys)
    (ok:ys.all (fast w)=true) : FermatBinaryOrderCheck.block w.odds (valid w) i=true := by
  apply FermatTableSlice.checked eq
  exact List.all_eq_true.mpr (fun d hd=>sound yp (List.all_eq_true.mp ok d hd))
end FermatBoundedGrid
#print axioms FermatBoundedGrid.cell
