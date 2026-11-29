import EleventhPartnerTableLow
import EleventhPartnerTableHigh

/-! The least ordinary prime outside the ten-prime core in the two-repeat
window. The upper bounds and the five possible values are kernel checked. -/
namespace FermatEleventhActual
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior
open FermatEleventhBudget (ok geometric narrow target height)
open FermatEleventhPotential (value)

def cutoff (z:ℕ):ℕ:=if z=65537 then 177482 else 155384
def single (z:ℕ):ℕ:=if z=65537 then 11500 else 15500

theorem exists_below {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne:y≠z) (yl:25000≤y) (branch:(z=65537 ∧ 40423≤y) ∨ 167772161≤z)
    (a48:48≤n.factorization 2) (known:core⊆ordinary n {y,z}) :
    ∃p∈ordinary n {y,z}\core,p<cutoff z := by
  by_contra! miss
  let S:Finset ℕ:={y,z}
  let P:=ordinary n S
  let X:=P\core
  let w:=value ok 2
  have yp:=((spec y).mp (by simp)).1
  have zp:=((spec z).mp (by simp)).1
  have zcase:z=65537 ∨ 167772161≤z:=branch.imp And.left id
  have zl:25000≤z:=by rcases zcase with h|h <;> omega
  have large (p:ℕ) (mp:p∈S) : 22421<p := by
    change p∈({y,z}:Finset ℕ) at mp
    simp only [mem_insert,mem_singleton] at mp; rcases mp with h|h <;> omega
  have xmin:155383<cutoff z:=by unfold cutoff; split <;> decide
  have gap (p:ℕ) (mp:p∈P) (low:p≤155383) : p∈core := by
    by_contra out
    have:=miss p (mem_sdiff.mpr ⟨mp,out⟩); omega
  have res:=FermatEleventhBoundary.residue hn two spec known
  have valid (p:ℕ) (mp:p∈X) : p.Prime ∧ cutoff z≤p ∧ p%3=1 :=
    ⟨(prime (mem_sdiff.mp mp).1).1,miss p mp,res p mp⟩
  have cap:=FermatEleventhBoundary.boundary hn two spec large known gap
  obtain ⟨M,U,ms,us,mers,leaf,price⟩:=FermatEleventhPaths.exterior hn two spec
    (fun p mp=>by have:=large p mp; omega) known (fun p mp h=>gap p mp (by omega)) res
    w FermatEleventhBoundary.cost
    (fun p mp=>FermatEleventhPotential.charge ok 2 (valid p mp).1.two_le)
    (fun p mp q mq _dv shape=>FermatEleventhPotential.step ok 2 (valid p mp).1.two_le
      (FermatEleventhBudget.ok_prime (valid q mq).1 (by have:=(valid q mq).2.1; omega)) shape)
    (fun c _=>FermatEleventhBoundary.nonneg c) (fun q mq c mc d _=>cap q mq c mc d)
  have budget : geometric (height (cutoff z) y)≤target (single z) ∨
      narrow (height (cutoff z) y)≤target (single z) := by
    rcases branch with ⟨eq,low⟩|big
    · simpa [cutoff,single,eq] using FermatEleventhBudgetLow.estimate yp low
    · have diff:z≠65537:=by omega
      simpa [cutoff,single,diff] using FermatEleventhBudgetHigh.estimate yp yl
  have rest:=FermatEleventhLeaves.leaves ne yp zp yl zcase xmin budget
    (fun q mq=>valid q (ms mq)) (fun q mq=>valid q (us mq)) mers leaf
  have threshold : target 1522+(target 2926+target (single z)+
      (if z=65537 then target 4060 else target 12)+target 30) ≤ 20100/1000000000 := by
    by_cases eq:z=65537 <;> simp only [single,eq,if_true,if_false] <;> decide +kernel
  rw [FermatEleventhBoundary.total] at price
  change (∑p∈X,1/(p:ℚ)) ≤ target 1522+(∑q∈M,w q)+(∑q∈U,w q) at price
  have necessary:=FermatEleventhAbundance.gap hn two spec ne yl zl a48 known
  change 20100/1000000000<∑p∈X,1/(p:ℚ) at necessary
  dsimp only [w] at price
  linarith only [price,rest,threshold,necessary]

theorem least_values {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne:y≠z) (yl:25000≤y) (branch:(z=65537 ∧ 40423≤y) ∨ 167772161≤z)
    (a48:48≤n.factorization 2) (known:core⊆ordinary n {y,z})
    (gap:∀p∈ordinary n {y,z},p<49468 → p∈core) :
    ∃p∈ordinary n {y,z}\core,p<cutoff z ∧ (∀q∈ordinary n {y,z}\core,p≤q) ∧
      (p=63463 ∨ p=131071 ∨ p=155383 ∨ p=2*y-1 ∨ p=4*y-1) := by
  let X:=ordinary n {y,z}\core
  obtain ⟨q,mq,cq⟩:=exists_below hn two spec ne yl branch a48 known
  have existsX:X.Nonempty:=⟨q,mq⟩
  let p:=X.min' existsX
  have mp:p∈X:=min'_mem _ _
  have least (r:ℕ) (mr:r∈X) : p≤r:=min'_le X r mr
  have cap:p<cutoff z:=lt_of_le_of_lt (least q mq) cq
  have bound:cutoff z≤177482:=by unfold cutoff; split <;> decide
  obtain ⟨pm,out⟩:=mem_sdiff.mp mp
  have low:49468≤p:=by by_contra! h; exact out (gap p pm h)
  have smallest (r:ℕ) (mr:r∈ordinary n {y,z}) (lt:r<p) : r∈core := by
    by_contra o
    exact (not_le_of_gt lt) (least r (mem_sdiff.mpr ⟨mr,o⟩))
  exact ⟨p,mp,cap,least,FermatEleventhChoices.classify_min hn two spec rfl yl
    (branch.imp And.left id) known pm out smallest low (by omega) (FermatEleventhBoundary.residue hn two spec known p mp)⟩

end FermatEleventhActual
