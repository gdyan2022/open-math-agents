import FermatTenWindow14
import FermatFixed8039AllLayers
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Consequences of a small number of ordinary primes above a certified
window. The minimal count fixes the binary exponent and the odd parts of
both repeated-prime exponents. -/
namespace FermatTenEquality8039
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatOddSources
open FermatFixed8039DivisorCount
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

private def first : Finset ℕ := {1,8039,y,8039*y}

private theorem divisor_bounds {m : ℕ} (mp : 0 < m) (dv : 8039 * y ∣ m) :
    4 ≤ m.divisors.card ∧ (m ≠ 8039*y → 6 ≤ m.divisors.card):=by
  have sub:first ⊆ m.divisors:=by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨((by decide +kernel : ∀q ∈ first,q ∣ 8039*y) p hp).trans dv,mp.ne'⟩
  have size:first.card=4:=by decide +kernel
  refine ⟨size ▸ card_le_card sub,?_⟩
  intro more
  obtain ⟨k,eq⟩:=dv
  have kp:1 < k:=by
    change m=12408108071*k at eq
    change m ≠ 12408108071 at more
    omega
  have mt:8039*y < m:=lt_of_le_of_ne (Nat.le_of_dvd mp ⟨k,eq⟩) (Ne.symm more)
  have mf:m ∉ first:=by
    intro mem
    exact (not_le_of_gt mt) ((by decide +kernel : ∀p ∈ first,p ≤ 8039*y) m mem)
  have put {r:ℕ} (rf:r ∉ first) (rd:r ∣ m) (lt:r < m) : 6 ≤ m.divisors.card:=by
    have other:m ∉ insert r first:=by simp [ne_of_gt lt,mf]
    have both:insert m (insert r first) ⊆ m.divisors:=by
      exact insert_subset (Nat.mem_divisors.mpr ⟨dvd_refl _,mp.ne'⟩)
        (insert_subset (Nat.mem_divisors.mpr ⟨rd,mp.ne'⟩) sub)
    have cap:=card_le_card both
    rw [card_insert_of_notMem other,card_insert_of_notMem rf,size] at cap
    exact cap
  by_cases same : y*k=8039*y
  · have ke:k=8039:=by change 1543489*k=12408108071 at same; omega
    subst k
    rw [eq]
    exact (by decide +kernel : 6 ≤ (insert (8039^2*y) (insert (8039^2) first)).card).trans
      (card_le_card (fun p hp=>Nat.mem_divisors.mpr ⟨(by decide +kernel :
        ∀q ∈ insert (8039^2*y) (insert (8039^2) first),q ∣ 8039*y*8039) p hp,by decide⟩))
  · have gt:y < y*k:=by change 1543489 < 1543489*k; omega
    have rf:y*k ∉ first:=by
      intro mem
      simp only [first,mem_insert,mem_singleton] at mem
      change 1543489 < 1543489*k at gt
      change 1543489*k ≠ 8039*1543489 at same
      change 1543489*k=1 ∨ 1543489*k=8039 ∨ 1543489*k=1543489 ∨ 1543489*k=8039*1543489 at mem
      omega
    have mx:m=8039*(y*k):=by rw [eq,Nat.mul_assoc]
    exact put rf (mx ▸ dvd_mul_left _ _) (by rw [mx]; exact lt_mul_of_one_lt_left (by omega) (by decide))

theorem bound {n m W K L:ℕ} (pool:List ℕ) (h:Branch n y m) (bad:¬Squarefree (seed n))
    (off:∀p ∈ ordinary n {65537,y},p ≤ W → ¬p ∣ seed n ∧ ¬p ∣ shift n y ∧ ¬p ∣ shift n 65537)
    (all:∀p ∈ outside n y,p ≤ W → p ∈ pool) (small:pool.length ≤ K) (bits:W ≤ 2^L)
    (cap:(10+K)*L ≤ 1300000) :
    m.divisors.card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+4 ≤ ((outside n y).filter (fun p=>W < p)).card:=by
  have cov:∀p ∈ ordinary n {65537,y},p ≤ W → p ∈ core∪pool.toFinset:=by
    intro p pm lim
    by_cases c:p ∈ core
    · exact mem_union_left _ c
    · exact mem_union_right _ (List.mem_toFinset.mpr (all p (mem_sdiff.mpr ⟨pm,c⟩) lim))
  have size:(core∪pool.toFinset).card ≤ 10+K:=by
    have cs:core.card=10:=by decide +kernel
    have sz:=card_union_le core pool.toFinset
    have len:=List.toFinset_card_le pool
    omega
  have a:=FermatFixed8039AllLayers.count h off cov size bits cap
  have b:=FermatFixed8039RankCount.count h bad
  omega

theorem minimal {n m W:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (bound:m.divisors.card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+4 ≤ ((outside n y).filter (fun p=>W < p)).card) :
    (m ≠ 8039*y → 12 ≤ ((outside n y).filter (fun p=>W < p)).card) ∧
    (((outside n y).filter (fun p=>W < p)).card ≤ 10 →
      n.factorization 2=198529729136 ∧ oddPart (n.factorization y)=1 ∧ oddPart (n.factorization 65537)=1):=by
  have nonempty {q:ℕ} (mem:q ∈ ({65537,y}:Finset ℕ)):0 < (oddPart (n.factorization q)).divisors.card:=by
    obtain ⟨pr,_,sq⟩:=(h.repeats q).mp mem
    have e:2 ≤ n.factorization q:=(pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
    have v:0 < oddPart (n.factorization q):=Nat.ordCompl_pos 2 (by omega)
    exact card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.ne'⟩⟩
  have u:=nonempty (q:=y) (by simp)
  have v:=nonempty (q:=65537) (by simp)
  obtain ⟨four,six⟩:=divisor_bounds h.odd.pos (FermatFixed8039BinaryBlocks.indices h bad)
  refine ⟨fun ne=>by have:=six ne; omega,?_⟩
  intro ten
  have eq:m=8039*y:=by by_contra ne; have:=six ne; omega
  refine ⟨by rw [h.exponent,eq]; decide,(Nat.divisors_card_eq_one_iff _).mp (by omega),
    (Nat.divisors_card_eq_one_iff _).mp (by omega)⟩
end FermatTenEquality8039
#print axioms FermatTenEquality8039.bound
#print axioms FermatTenEquality8039.minimal
