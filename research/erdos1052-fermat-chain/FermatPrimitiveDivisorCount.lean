import FermatPrimitiveMultiplierGrowth

/-! Distinct cofactor divisors force distinct distant ordinary primes.
Their exact orders also impose a common arithmetic progression. -/
namespace FermatPrimitiveDivisorCount
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039Phase (y)
open FermatFixed8039BinaryBlocks (rank)
open EarlierPairArithmetic.FermatActualExterior

theorem progression {n m d p:ℕ} (h:Branch n y m) (dm:d∣m) (mem:p∈ranked n y d):
    192*d∣p-1:=by
  have ord:=mem_filter.mp mem
  have po:p∈ordinary n {65537,y}:=(mem_sdiff.mp (mem_filter.mp ord.1).1).1
  obtain ⟨pp,nt⟩:=prime po
  have pz:p≠65537:=fun e=>(mem_filter.mp po).2 (e ▸ (by simp))
  have mod:=FermatBinaryCongruences.other_residue h pp pz (mem_filter.mp ord.1).2
    (fun no _=>False.elim ((by decide : ¬y%3=2) no))
  have pre:192∣p-1:=by omega
  let _ : Fact p.Prime:=⟨pp⟩
  have nz:(-(65536:ZMod p))≠0:=by
    intro z
    have f:p∣65536:=(ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_ofNat] using neg_eq_zero.mp z)
    exact nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow (show p∣2^16 from f)))
  have dv:=ZMod.orderOf_dvd_card_sub_one nz
  change rank p∣p-1 at dv
  rw [ord.2] at dv
  have co2:Nat.Coprime 2 d:=Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun ed=>h.odd.not_two_dvd_nat (ed.trans dm))
  have co3:Nat.Coprime 3 d:=(by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (fun ed=>by
    have low:=FermatK4First193.least_prime h (by decide : Nat.Prime 3) (ed.trans dm)
    omega)
  have both:(192:ℕ).Coprime d:=(co2.pow_left 6).mul_left co3
  exact both.mul_dvd_of_dvd_of_dvd pre dv

theorem count {n u m t:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) (shape:m=12408108071*t)
    (j:ℕ):
    (t.divisors.filter (fun (s:ℕ) => j ≤ s.primeFactorsList.length)).card≤
    ((roots n u).filter (fun p=>10^(1577*4^j)<p)).card:=by
  classical
  let S:=t.divisors.filter (fun (s:ℕ) => j ≤ s.primeFactorsList.length)
  let P:=(roots n u).filter (fun p=>10^(1577*4^j)<p)
  have find (s:ℕ) (sm:s∈S):∃p∈P,rank p=12408108071*s:=by
    have sv:=mem_filter.mp sm
    obtain ⟨p,pm,high⟩:=FermatPrimitiveMultiplierGrowth.divisor h bad shape (Nat.dvd_of_mem_divisors sv.1)
    have lower:4^j≤(4:ℕ)^s.primeFactorsList.length:=Nat.pow_le_pow_right (by decide) sv.2
    have power:=Nat.pow_le_pow_right (by decide : 0<(10:ℕ)) (Nat.mul_le_mul_left 1577 lower)
    exact ⟨p,mem_filter.mpr ⟨(mem_filter.mp pm).1,power.trans_lt high⟩,(mem_filter.mp pm).2⟩
  let pick (s:ℕ):ℕ:=if sm:s∈S then (find s sm).choose else 0
  have spec {s:ℕ} (sm:s∈S):pick s∈P ∧ rank (pick s)=12408108071*s:=by
    simp only [pick,dif_pos sm]
    exact (find s sm).choose_spec
  apply card_le_card_of_injOn pick (fun s sm=>(spec sm).1)
  intro a am b bm eq
  have v:=congrArg rank eq
  rw [(spec am).2,(spec bm).2] at v
  omega

theorem divisor_count {n u m t:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) (shape:m=12408108071*t):
    t.divisors.card≤((roots n u).filter (fun p=>10^1577<p)).card:=by
  simpa using count h bad shape 0
end FermatPrimitiveDivisorCount
#print axioms FermatPrimitiveDivisorCount.progression
#print axioms FermatPrimitiveDivisorCount.count
#print axioms FermatPrimitiveDivisorCount.divisor_count
