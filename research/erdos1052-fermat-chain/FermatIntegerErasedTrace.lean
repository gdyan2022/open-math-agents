import FermatErasedProductBound

/-! Cross multiplication checks each rational abundance comparison using
natural numbers. The bound for the product denominator remains separate
from the denominator used to track predicted abundance. -/
namespace FermatIntegerErasedTrace
open FermatAdaptiveSeparation

def check (A L R D V n d:ℕ) : List ℕ → Bool
  | [] => decide (V.size+(2*R*D).size*(2^(R-1)-1)≤A)
  | u::rest => decide (n*(u+1)+2*R*d<2*d*(u+1)) &&
      (decide (u<L) || check A L (R-1) (D*u) (V*u) (n*(L+1)) (d*L) rest)

private theorem gap {n d R u:ℕ} (dp:0<d)
    (num:n*(u+1)+2*R*d<2*d*(u+1)) :
    ratio n d<2*(1-(R:ℚ)/((u:ℚ)+1)) := by
  have hd:(0:ℚ)<d:=by exact_mod_cast dp
  have hu:(0:ℚ)<(u:ℚ)+1:=by positivity
  have h:(n:ℚ)*(u+1)+2*R*d<2*d*(u+1):=by exact_mod_cast num
  unfold ratio
  field_simp
  nlinarith only [h]

theorem correct {A L R D V n d:ℕ} (dp:0<d) (lp:0<L) (steps:List ℕ)
    (ok:check A L R D V n d steps=true) :
    FermatErasedProductBound.check A L R D V (ratio n d) steps=true := by
  induction steps generalizing R D V n d with
  | nil=>exact ok
  | cons u us ih=>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (gap dp (of_decide_eq_true head)),?_⟩
    rcases Bool.or_eq_true_iff.mp tail with small|more
    · exact Bool.or_eq_true_iff.mpr (Or.inl small)
    · apply Bool.or_eq_true_iff.mpr; right
      rw [join dp lp]
      exact ih (Nat.mul_pos dp lp) more

end FermatIntegerErasedTrace
#print axioms FermatIntegerErasedTrace.correct
