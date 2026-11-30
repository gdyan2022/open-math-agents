import FermatFixedPoolActual

/-! The exact abundance of the selected pool and the two-sided test used
for finite enumeration of fixed partners. The term M may use any verified
lower bounds on the exponents of the three nonsimple components. -/
namespace FermatFixedPoolActual
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixedPoolForest (ratio budget)

def target:ℚ:=34360432957/34359738368
def factor (y a e f:ℕ) : ℚ := (1+1/(2:ℚ)^a)*(1+1/(65537:ℚ)^e)*(1+1/(y:ℚ)^f)

theorem balance {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (L:Finset ℕ)
    (legal:selected n L⊆outside n y) :
    factor y (n.factorization 2) (n.factorization 65537) (n.factorization y)*
      ratio (selected n L)*ratio (remaining n y L)=target := by
  let S:Finset ℕ:={65537,y}
  let U:=ordinary n S
  let X:=selected n L
  let P:=remaining n y L
  have coreProd:ratio core=(68719476736/34360432957:ℚ):=by decide +kernel
  have eq1:ratio (outside n y)*ratio core=ratio U:=prod_sdiff (base h)
  have eq2:ratio P*ratio X=ratio (outside n y):=prod_sdiff legal
  have yp:=(h.repeats y).mp (by simp)
  have yq:(0:ℚ)<y:=by exact_mod_cast yp.1.pos
  have rep:(shifted n S:ℚ)/(powers n S:ℚ)=
      (1+1/(65537:ℚ)^n.factorization 65537)*(1+1/(y:ℚ)^n.factorization y):=by
    simp only [S,EarlierPairArithmetic.FermatActualExterior.shifted,powers,prod_pair ne.symm,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    field_simp [yq.ne']; ring
  have big:=FermatEleventhAbundance.ratio_formula h.perfect (Nat.dvd_of_mem_primeFactors (binary h)) h.repeats
  change (1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*ratio U=2 at big
  rw [rep,←eq1,coreProd,←eq2] at big
  change factor y (n.factorization 2) (n.factorization 65537) (n.factorization y)*ratio X*ratio P=target
  unfold factor target
  linear_combination (34360432957/68719476736:ℚ)*big

theorem bounds {n y m B a e f:ℕ} (h:Branch n y m) (ne:y≠65537)
    (al:a≤n.factorization 2) (el:e≤n.factorization 65537) (fl:f≤n.factorization y)
    (L:Finset ℕ) (legal:selected n L⊆outside n y) (complete:∀p∈outside n y,p≤B → p∈L)
    (grid:Finset ℕ) (cut:ℕ→ℕ)
    (ok:∀d∈grid,d≠0 ∧ ∀r:ℕ,r.Prime → r∣d → r∈({65537,y}:Finset ℕ))
    (before:∀d∈grid,cut d=0 ∨ 2^(cut d-1)*d≤B+1) :
    let X:=selected n L
    let b:=budget B (available X).card (FermatFixedPoolSmooth.price 65537 y grid cut)
    ratio X≤target ∧ target*(1-b)≤factor y a e f*ratio X := by
  let X:=selected n L
  let P:=remaining n y L
  let b:=budget B (available X).card (FermatFixedPoolSmooth.price 65537 y grid cut)
  let current:=factor y (n.factorization 2) (n.factorization 65537) (n.factorization y)
  have bal:current*ratio X*ratio P=target:=balance h ne L legal
  have ge (T:Finset ℕ):1≤ratio T:=Finset.one_le_prod (fun p _=>le_add_of_nonneg_right (div_nonneg zero_le_one (Nat.cast_nonneg p)))
  have row {x d:ℕ} : (1:ℚ)≤1+1/(x:ℚ)^d:=le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg x) d))
  have one:1≤current:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le row row) row
  have yp:=(h.repeats y).mp (by simp)
  have mono {x i j:ℕ} (pr:x.Prime) (ij:i≤j) : 1+1/(x:ℚ)^j≤1+1/(x:ℚ)^i:=by
    have pos:(0:ℚ)<x:=by exact_mod_cast pr.pos
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ (by exact_mod_cast pr.one_le) ij))
  have maxF:current≤factor y a e f:=by
    unfold current factor
    exact mul_le_mul (mul_le_mul (mono Nat.prime_two al) (mono (by norm_num1) el) (zero_le_one.trans row)
      (zero_le_one.trans row)) (mono yp.1 fl) (zero_le_one.trans row) (by positivity)
  change ratio X≤target ∧ target*(1-b)≤factor y a e f*ratio X
  constructor
  · rw [←bal]
    calc _ = 1*ratio X := (one_mul _).symm
         _ ≤ current*ratio X := mul_le_mul_of_nonneg_right one (zero_le_one.trans (ge X))
         _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans one) (zero_le_one.trans (ge X))) (ge P)
  · by_cases small:b<1
    · have tail:=actual h L legal complete (fun T big odd smooth=>FermatFixedPoolSmooth.pure T grid cut
          (by norm_num1) yp.1 ne.symm big odd smooth ok before) small
      change ratio P*(1-b)≤1 at tail
      rw [←bal,mul_assoc (current*ratio X)]
      exact (mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans one) (zero_le_one.trans (ge X))) tail).trans
        (mul_le_mul_of_nonneg_right maxF (zero_le_one.trans (ge X)))
    · have lo:1-b≤0:=by linarith
      have above:0≤factor y a e f*ratio X:=mul_nonneg ((zero_le_one.trans one).trans maxF) (zero_le_one.trans (ge X))
      exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num [target]) lo).trans above

end FermatFixedPoolActual
#print axioms FermatFixedPoolActual.balance
#print axioms FermatFixedPoolActual.bounds
