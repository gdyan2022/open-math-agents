import FermatFixed8039Phase
import LowIndexEighteen

/-! The two repeated odd primes cannot supply one another for partner
1543489. At the unique phase at which 65537 could be supplied, removing
its single copy from the base layer leaves a forbidden factor 2 modulo 3. -/
namespace FermatFixed8039Cross
open Finset FermatK4MultiplierWindow FermatFixed8039Phase
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (excluded_residue)

private def cofactor : ℕ := (y^32768+1)/(2*65537)

theorem excludes_middle {n m:ℕ} (h:Branch n y m) : n.factorization y % 65536≠32768 := by
  have rep:=(h.repeats y).mp (by simp)
  have yn: y∣n:=(dvd_pow_self y (by decide : 2≠0)).trans rep.2.2
  exact excluded_residue (q:=cofactor) (d:=32768) h.perfect rep.1 yn (by decide +kernel)
    (by decide +kernel) (minor h (by decide +kernel) (by decide +kernel))

private theorem fast {x v e r:ℕ} (run:FermatK4LucasTable.power r x e=(e,v)) :
    (x:ZMod r)^e=(v:ZMod r) := F64ThirtyOne.eval_power run

theorem no_fixed {n m:ℕ} (h:Branch n y m) : ¬65537∣y^n.factorization y+1 := by
  intro hit
  have zero:= (ZMod.natCast_eq_zero_iff _ _).mpr hit
  have neg:(y:ZMod 65537)^n.factorization y = -1:=eq_neg_of_add_eq_zero_left
    (by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using zero)
  have half:(y:ZMod 65537)^32768 = -1:=by
    exact (fast (by decide +kernel : FermatK4LucasTable.power 65537 y 32768=(32768,65536))).trans (by decide)
  have per:orderOf (y:ZMod 65537)=2^(15+1):=orderOf_eq_prime_pow (p:=2) (n:=15)
    (by change (y:ZMod 65537)^32768≠1; rw [half]; decide)
    (by
      have e : (y:ZMod 65537)^(2^(15+1))=(1:ℕ):=fast (by decide +kernel)
      exact e.trans Nat.cast_one)
  have full:(y:ZMod 65537)^(n.factorization y+32768)=1:=by rw [pow_add,neg,half]; norm_num
  have d:=orderOf_dvd_of_pow_eq_one full
  rw [per] at d
  change 65536∣n.factorization y+32768 at d
  exact excludes_middle h (by omega)

theorem no_partner {n m:ℕ} (h:Branch n y m) : ¬y∣65537^n.factorization 65537+1 := by
  have ord:({65537,y}:Finset ℕ)={y,65537}:=by decide
  have full:=FermatLowDirectPhase.divisible h.perfect (ord ▸ h.repeats) h.lower h.upper (ord ▸ FermatBinaryPartition.base h)
  obtain ⟨t,ft⟩:=full
  intro hit
  have zero:=(ZMod.natCast_eq_zero_iff _ _).mpr hit
  have neg:(65537:ZMod y)^n.factorization 65537 = -1:=eq_neg_of_add_eq_zero_left
    (by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using zero)
  have period:(65537:ZMod y)^(128*8039)=1:=by
    exact (fast (by decide +kernel : FermatK4LucasTable.power y 65537 (128*8039)=(128*8039,1))).trans Nat.cast_one
  have id:(n.factorization 65537)*8039=(128*8039)*t:=by rw [ft]; ring
  have same:=congrArg (fun q:ZMod y=>q^8039) neg
  change ((65537:ZMod y)^n.factorization 65537)^8039=(-1:ZMod y)^8039 at same
  rw [←pow_mul,id,pow_mul,period,one_pow,show (-1:ZMod y)^8039=(-1) by exact (by decide : Odd 8039).neg_one_pow] at same
  exact (by decide : (1:ZMod y)≠-1) same

end FermatFixed8039Cross
#print axioms FermatFixed8039Cross.excludes_middle
#print axioms FermatFixed8039Cross.no_fixed
#print axioms FermatFixed8039Cross.no_partner
