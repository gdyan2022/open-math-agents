import FermatBinaryRootResidues
import FermatBinaryOrdinaryPart

/-! Both the partner index and the mixed binary index have an ordinary
root whose successor is divisible by neither repeated prime. The two
witnesses have different multiplicative orders. -/
namespace FermatFixed8039CleanRoots
open Finset FermatFixed8039Phase FermatK4MultiplierWindow FermatBinaryPartition
open FermatSymbolicCyclotomicPair FermatSymbolicMixedRoots FermatFixed8039BinaryBlocks
open FermatBinaryRootResidues FermatBinaryOrdinaryPart

private theorem from_residues {n m v d:ℕ} (h:Branch n v m) (dm:d∣m) (od:Odd d) (vd:v∣d)
    (vt:65537<v) (maximal:∀p:ℕ,p.Prime → p∣d → p≤v) (different:(v:ZMod 65537)^2≠1)
    (phase:(value 65536 (2*d)≡1 [MOD v] ∧ value 65536 (2*d)≡v [MOD 65537]) ∨
      (value 65536 (2*d)≡0 [MOD v] ∧ value 65536 (2*d)≡1 [MOD 65537])) :
    ∃q∈ranked n v d,¬v∣q+1 ∧ ¬65537∣q+1:=by
  classical
  let V:=value 65536 (2*d)
  obtain ⟨T,subset,shape⟩:=FermatBinaryOrdinaryPart.product h dm od vd vt maximal
  change V=(if v∣V then v else 1)*(∏p∈T,p) at shape
  change (V≡1 [MOD v] ∧ V≡v [MOD 65537]) ∨ (V≡0 [MOD v] ∧ V≡1 [MOD 65537]) at phase
  have found:∃q∈T,¬65537∣q+1:=by
    rcases phase with ⟨one,partner⟩|⟨zero,unit⟩
    · have absent:¬v∣V:=fun dv=>(not_le_of_gt (show 1<v by omega))
        (Nat.le_of_dvd (by decide : 0<1) ((one.dvd_iff (dvd_refl v)).mp dv))
      rw [if_neg absent] at shape
      apply select shape
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr partner,Nat.cast_one,one_pow]
      exact different
    · have yes:v∣V:=Nat.modEq_zero_iff_dvd.mp zero
      rw [if_pos yes] at shape
      apply select shape
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr unit,Nat.cast_one,one_pow]
      exact Ne.symm different
  obtain ⟨q,qm,off⟩:=found
  exact ⟨q,subset qm,index_off (subset qm) vd (by omega),off⟩

private theorem both {n m u v:ℕ} (h:Branch n v m) (div:u*v∣m) (up:u.Prime)
    (u2:2<u) (uv:u<v) (vt:65537<v) (square:(v:ZMod 65537)^2≠1)
    (s0:singleTest 65536 v 1 v 65537 1=true) (s1:singleTest 65536 v 65537 65537 1 v=true)
    (m0:mixedTest 65536 u v v v 286832 0=true)
    (m1:mixedTest 65536 u v (65537*65537) 65537 53398 1=true) :
    (∃q∈ranked n v v,¬v∣q+1 ∧ ¬65537∣q+1) ∧
    (∃q∈ranked n v (u*v),¬v∣q+1 ∧ ¬65537∣q+1):=by
  have vp:=((h.repeats v).mp (by simp)).1
  have vo:=vp.odd_of_ne_two (by omega)
  have uo:=up.odd_of_ne_two (by omega)
  have nu:¬u∣2:=fun dv=>(not_le_of_gt u2) (Nat.le_of_dvd (by decide) dv)
  have nv:¬v∣2*u:=by
    intro dv
    rcases vp.dvd_mul.mp dv with a|b
    · have:=Nat.le_of_dvd (by decide : 0<2) a; omega
    · exact (not_le_of_gt uv) (Nat.le_of_dvd up.pos b)
  constructor
  · apply from_residues h ((dvd_mul_left v u).trans div) vo (dvd_refl v) vt
      (fun p _ pd=>Nat.le_of_dvd vp.pos pd) square (Or.inl ?_)
    exact ⟨FermatBinaryRootResidues.single (by decide) vp vo s0,
      FermatBinaryRootResidues.single (by decide) vp vo s1⟩
  · apply from_residues h div (uo.mul vo) (dvd_mul_left v u) vt ?_ square (Or.inr ?_)
    · intro p pp pd
      rcases pp.dvd_mul.mp pd with a|b
      · exact (Nat.le_of_dvd up.pos a).trans uv.le
      · exact Nat.le_of_dvd vp.pos b
    · exact ⟨FermatBinaryRootResidues.mixed up vp nu nv m0,FermatBinaryRootResidues.mixed up vp nu nv m1⟩

private theorem s0:singleTest 65536 y 1 y 65537 1=true:=by decide +kernel
private theorem s1:singleTest 65536 y 65537 65537 1 y=true:=by decide +kernel
private theorem m0:mixedTest 65536 8039 y y y 286832 0=true:=by decide +kernel
private theorem m1:mixedTest 65536 8039 y (65537*65537) 65537 53398 1=true:=by decide +kernel

theorem paired {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    ∃p∈pool n y,∃q∈pool n (8039*y),p≠q ∧
      (¬y∣p+1 ∧ ¬65537∣p+1) ∧ (¬y∣q+1 ∧ ¬65537∣q+1):=by
  obtain ⟨⟨p,pm,cleanP⟩,⟨q,qm,cleanQ⟩⟩:=both h (indices h bad)
    (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) s0 s1 m0 m1
  change p∈pool n y at pm
  change q∈pool n (8039*y) at qm
  refine ⟨p,pm,q,qm,?_,cleanP,cleanQ⟩
  intro eq
  have rp:rank p=y:=(mem_filter.mp pm).2
  have rq:rank q=8039*y:=(mem_filter.mp qm).2
  exact (by decide : y≠8039*y) ((eq ▸ rp).symm.trans rq)

end FermatFixed8039CleanRoots
#print axioms FermatFixed8039CleanRoots.paired
