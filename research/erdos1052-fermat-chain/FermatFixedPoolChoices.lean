import FermatFixedPoolActual

/-! Closure and collision conditions for enumerating the canonical selected
pool, together with admissibility of rectangular grids of smooth odd parts. -/
namespace FermatFixedPoolActual
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open EarlierPairArithmetic.FermatOddSources (unique shift)

theorem selected_constraints {n y m:ℕ} (h:Branch n y m) (L:Finset ℕ)
    (legal:selected n L⊆outside n y) :
    let X:=selected n L
    (∀p∈X,∀r∈L,r.Prime → r≠2 → r∣p+1 → r∈X) ∧
    (∀p∈X,∀q∈X,∀r∈({223,7933,19423}:Finset ℕ)∪X,
      r∣p+1 → r∣q+1 → p=q) := by
  let X:=selected n L
  let U:=ordinary n {65537,y}
  have xo:X⊆U:=fun _ xp=>(mem_sdiff.mp (legal xp)).1
  have co:({223,7933,19423}:Finset ℕ)⊆U:=(show ({223,7933,19423}:Finset ℕ)⊆core by decide +kernel).trans (base h)
  have pf {p:ℕ} (pm:p∈U):p∈n.primeFactors:=mem_of_mem_erase (mem_filter.mp pm).1
  have ds {p:ℕ} (pm:p∈U) : p≠2 ∧ p≠y ∧ p≠65537:=by
    have off: p∉({65537,y}:Finset ℕ):=(mem_filter.mp pm).2
    exact ⟨(prime pm).2,fun e=>off (by simp [e]),fun e=>off (by simp [e])⟩
  have one {p:ℕ} (pm:p∈U):n.factorization p=1:=simple h (pf pm) (ds pm).1 (ds pm).2.1 (ds pm).2.2
  constructor
  · intro p xp r rm rp r2 dv
    have po:=xo xp
    exact mem_filter.mpr ⟨rm,step h (pf po) (ds po).1 (ds po).2.1 (ds po).2.2 rp r2 dv⟩
  · intro p pm q qm r rm dp dq
    have ro:r∈U:=(mem_union.mp rm).elim (fun v=>co v) (fun v=>xo v)
    apply unique h.perfect (prime ro).1 (ds ro).1 (one ro) (pf (xo pm)) (pf (xo qm))
    · simpa only [shift,one (xo pm),pow_one,add_comm] using dp
    · simpa only [shift,one (xo qm),pow_one,add_comm] using dq

def rectangle (z y I J:ℕ) : Finset ℕ :=
  (((range I).product (range J)).image (fun v : ℕ×ℕ=>z^v.1*y^v.2))

theorem rect_ok {z y:ℕ} (zp:z.Prime) (yp:y.Prime) (I J:ℕ) :
    ∀d∈rectangle z y I J,d≠0 ∧ ∀r:ℕ,r.Prime → r∣d → r∈({z,y}:Finset ℕ) := by
  intro d hd
  obtain ⟨⟨i,j⟩,_,rfl⟩:=mem_image.mp hd
  refine ⟨mul_ne_zero (pow_ne_zero _ zp.ne_zero) (pow_ne_zero _ yp.ne_zero),?_⟩
  intro r rp dv
  rcases rp.dvd_mul.mp dv with rz|ry
  · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq rp zp).mp (rp.dvd_of_dvd_pow rz)))
  · exact mem_insert_of_mem (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp yp).mp (rp.dvd_of_dvd_pow ry)))

end FermatFixedPoolActual
#print axioms FermatFixedPoolActual.selected_constraints
#print axioms FermatFixedPoolActual.rect_ok
