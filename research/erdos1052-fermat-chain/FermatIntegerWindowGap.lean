import FermatNestedOrdinaryCut
import FermatIntegerErasedTrace

/-! Integer comparisons for the three reserve windows and the lower endpoint. -/
namespace FermatIntegerWindowGap
open FermatAdaptiveSeparation FermatNestedOrdinaryCut

private def test (n d R a b c A B C D:ℕ) : Bool :=
  let product:=A*B*C*D
  let sum:=(R-a)*B*C*D+(a-b)*A*C*D+(b-c)*A*B*D+c*A*B*C
  decide (a≤R ∧ n*product+2*d*sum<2*d*product)

private theorem test_correct {n d R a b c A B C D:ℕ}
    (hd:0<d) (ha:0<A) (hb:0<B) (hc:0<C) (he:0<D) (ba:b≤a) (cb:c≤b)
    (proof:test n d R a b c A B C D=true) :
    ratio n d < 2*(1-(((R:ℚ)-a)/A+((a:ℚ)-b)/B+((b:ℚ)-c)/C+(c:ℚ)/D)) := by
  obtain ⟨ar,t⟩:=of_decide_eq_true proof
  have value : (n:ℚ)*(A*B*C*D)+2*d*(((R-a:ℕ):ℚ)*B*C*D+((a-b:ℕ):ℚ)*A*C*D+
      ((b-c:ℕ):ℚ)*A*B*D+c*A*B*C)<2*d*(A*B*C*D) := by exact_mod_cast t
  rw [Nat.cast_sub ar,Nat.cast_sub ba,Nat.cast_sub cb] at value
  have hp:(0:ℚ)<d:=by exact_mod_cast hd
  have h₁:(0:ℚ)<A:=by exact_mod_cast ha
  have h₂:(0:ℚ)<B:=by exact_mod_cast hb
  have h₃:(0:ℚ)<C:=by exact_mod_cast hc
  have h₄:(0:ℚ)<D:=by exact_mod_cast he
  unfold ratio
  field_simp
  linarith only [value]

def gap (xs:List ℕ) (r u n d:ℕ) : Bool :=
  test n d r (need₁ xs) (need₂ xs) (need₃ xs)
    (u+1) (max u (10^18)+1) (max u (10^30)+1) (max u (10^60)+1)

theorem gap_correct {xs:List ℕ} {r u n d:ℕ} (hd:0<d) (g:gap xs r u n d=true) :
    ratio n d<2*(1-FermatNestedOrdinaryCut.cost xs r u) := by
  have v:=test_correct hd (Nat.succ_pos u) (Nat.succ_pos (max u (10^18)))
    (Nat.succ_pos (max u (10^30))) (Nat.succ_pos (max u (10^60)))
    (le_max_right _ _ : need₂ xs≤need₁ xs) (le_max_right _ _ : need₃ xs≤need₂ xs) g
  unfold FermatNestedOrdinaryCut.cost FermatNestedReserveGap.cost FermatNestedReserveGap.inv
  simp only [Nat.cast_succ,need₁,div_eq_mul_inv,one_mul] at v ⊢
  linarith only [v]

theorem floor_correct {n d l:ℕ} (dp:0<d) (ll:1<l) (num:2*d*(l-1)<n*l):
    2<ratio n d*unit (l-1) := by
  rw [join dp (by omega : 0<l-1)]
  have e:l-1+1=l:=by omega
  rw [e]
  unfold ratio
  apply (lt_div_iff₀ (by exact_mod_cast Nat.mul_pos dp (by omega : 0<l-1) : 0<((d*(l-1):ℕ):ℚ))).mpr
  exact_mod_cast (show 2*(d*(l-1))<n*l by simpa only [Nat.mul_assoc] using num)

end FermatIntegerWindowGap
#print axioms FermatIntegerWindowGap.gap_correct
#print axioms FermatIntegerWindowGap.floor_correct
