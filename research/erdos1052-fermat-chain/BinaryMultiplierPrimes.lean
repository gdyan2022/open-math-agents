import BinaryMultiplierThirteen
import ShortPartnerOrder
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! If the binary exponent of a unitary perfect number on the index-four
two-repeated-prime branch is 16m, every prime divisor of m is at least 101.
The core, gap and partner interval are those of reduction #104827. The
bound excludes binary exponents strictly between 16 and 1616 on this
branch. The factor inputs are drawn partly from the Cunningham Project;
their modular certificates are completely checked by the Lean kernel.
The layer at 80 and the factor 44479210368001 also appear in @survexman's
#50014. The partial-order primality test is @CataP97's (9e4661effc).
For the related single-repeat 208-layer argument see #47525. -/

/- A common constant-time-size primality test up to one million.
A composite in this range has a prime divisor at most one thousand. -/
namespace FermatK4SmallPrime
private abbrev mask : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
private def block (k : ℕ) : Prop := ∀j:Fin 32, let p:=32*k+j.val
  p ≤ 1000 → p.Prime → p∣mask
private instance (k : ℕ) : Decidable (block k) := by unfold block; infer_instance
private theorem b0 : block 0 := by decide +kernel
private theorem b1 : block 1 := by decide +kernel
private theorem b2 : block 2 := by decide +kernel
private theorem b3 : block 3 := by decide +kernel
private theorem b4 : block 4 := by decide +kernel
private theorem b5 : block 5 := by decide +kernel
private theorem b6 : block 6 := by decide +kernel
private theorem b7 : block 7 := by decide +kernel
private theorem b8 : block 8 := by decide +kernel
private theorem b9 : block 9 := by decide +kernel
private theorem b10 : block 10 := by decide +kernel
private theorem b11 : block 11 := by decide +kernel
private theorem b12 : block 12 := by decide +kernel
private theorem b13 : block 13 := by decide +kernel
private theorem b14 : block 14 := by decide +kernel
private theorem b15 : block 15 := by decide +kernel
private theorem b16 : block 16 := by decide +kernel
private theorem b17 : block 17 := by decide +kernel
private theorem b18 : block 18 := by decide +kernel
private theorem b19 : block 19 := by decide +kernel
private theorem b20 : block 20 := by decide +kernel
private theorem b21 : block 21 := by decide +kernel
private theorem b22 : block 22 := by decide +kernel
private theorem b23 : block 23 := by decide +kernel
private theorem b24 : block 24 := by decide +kernel
private theorem b25 : block 25 := by decide +kernel
private theorem b26 : block 26 := by decide +kernel
private theorem b27 : block 27 := by decide +kernel
private theorem b28 : block 28 := by decide +kernel
private theorem b29 : block 29 := by decide +kernel
private theorem b30 : block 30 := by decide +kernel
private theorem b31 : block 31 := by decide +kernel

private theorem divides {p : ℕ} (hp : p.Prime) (hi : p ≤ 1000) : p∣mask := by
  have table (i : Fin 32) : block i.val := by
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
    · exact b7
    · exact b8
    · exact b9
    · exact b10
    · exact b11
    · exact b12
    · exact b13
    · exact b14
    · exact b15
    · exact b16
    · exact b17
    · exact b18
    · exact b19
    · exact b20
    · exact b21
    · exact b22
    · exact b23
    · exact b24
    · exact b25
    · exact b26
    · exact b27
    · exact b28
    · exact b29
    · exact b30
    · exact b31
  have h := table ⟨p/32,by omega⟩ ⟨p%32,Nat.mod_lt _ (by decide)⟩
  change 32*(p/32)+p%32 ≤ 1000 → (32*(p/32)+p%32).Prime → 32*(p/32)+p%32∣mask at h
  rw [show 32*(p/32)+p%32=p by omega] at h
  exact h hi hp

def check (p : ℕ) : Bool := if p ≤ 1000 then decide p.Prime else
  decide (p ≤ 1000000 ∧ Nat.Coprime p mask)

theorem sound {p : ℕ} (tested : check p=true) : p.Prime := by
  unfold check at tested
  split at tested
  · exact of_decide_eq_true tested
  · rename_i large
    obtain ⟨cap,cop⟩ : p ≤ 1000000 ∧ p.Coprime mask := of_decide_eq_true tested
    by_contra nonprime
    let q:=p.minFac
    have pr : q.Prime := Nat.minFac_prime (by omega : p≠1)
    have qlo : q ≤ 1000 := by
      have sq := Nat.minFac_sq_le_self (by omega : 0<p) nonprime
      change q^2 ≤ p at sq
      by_contra! bigger
      have m := Nat.pow_le_pow_left (show 1001 ≤ q by omega) 2
      omega
    have common := Nat.dvd_gcd (Nat.minFac_dvd p) (divides pr qlo)
    rw [cop.gcd_eq_one] at common
    exact pr.not_dvd_one common

private def factors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997]

private theorem factors_small : factors.all (fun q=>decide (0<q ∧ q ≤ 1000))=true := by decide +kernel

theorem complete {p : ℕ} (prime : p.Prime) (cap : p ≤ 1000000) : check p=true := by
  unfold check
  split
  · exact decide_eq_true prime
  · rename_i high
    apply decide_eq_true
    refine ⟨cap,prime.coprime_iff_not_dvd.mpr ?_⟩
    rw [show mask=factors.prod by decide +kernel]
    intro d
    obtain ⟨q,hq,dq⟩ := (Prime.dvd_prod_iff prime.prime).mp d
    have low : 0<q ∧ q ≤ 1000 := of_decide_eq_true (List.all_eq_true.mp factors_small q hq)
    have := Nat.le_of_dvd low.1 dq
    omega

end FermatK4SmallPrime

namespace FermatK4LucasTable
def power (n a e : ℕ) : ℕ×ℕ :=
  e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
    (z.1*2+b.toNat,(z.2*z.2*(if b then a else 1))%n)) (0,1)


end FermatK4LucasTable

/- Reuse @CataP97's partial-order criterion (9e4661effc) with the
same packed Lucas records. A certificate is accepted as soon as the
chosen prime powers have product strictly larger than the square root.
The unit test uses the natural representative r+(n-1) of r-1 modulo n. -/
namespace FermatK4Pocklington
open FermatK4LucasTable (power)

def takePart (n : ℕ) (acc : ℕ) : List (ℕ×ℕ) → List (ℕ×ℕ)
  | [] => []
  | c::cs => if n<acc^2 then [] else c::takePart n (acc*c.1^c.2) cs

def node (accept : ℕ→Bool) (n a : ℕ) (pieces : List (ℕ×ℕ)) : Bool :=
  let ps:=takePart n 1 pieces.reverse
  let F:=(ps.map (fun c=>c.1^c.2)).prod
  decide (1<n ∧ F∣n-1 ∧ n<F^2) &&
  decide (power n a (n-1)=(n-1,1)) &&
  ps.all (fun c=>accept c.1 && decide (c.1<n) &&
    let e:=(n-1)/c.1
    let z:=power n a e
    decide (z.1=e ∧ Nat.Coprime (z.2+(n-1)) n))

theorem node_sound {accept : ℕ→Bool} {n a : ℕ} {fs : List (ℕ×ℕ)}
    (ih : ∀q,q<n → accept q=true → q.Prime) (h : node accept n a fs=true) : n.Prime := by
  let ps:=takePart n 1 fs.reverse
  let F:=(ps.map (fun c=>c.1^c.2)).prod
  obtain ⟨prior,rows⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨shape,full⟩ := Bool.and_eq_true_iff.mp prior
  obtain ⟨large,dvd,size⟩ : 1<n ∧ F∣n-1 ∧ n<F^2 := of_decide_eq_true shape
  have top : power n a (n-1)=(n-1,1) := of_decide_eq_true full
  have info (c : ℕ×ℕ) (mc : c∈ps) : c.1.Prime ∧
      (power n a ((n-1)/c.1)).1=(n-1)/c.1 ∧
      Nat.Coprime ((power n a ((n-1)/c.1)).2+(n-1)) n := by
    obtain ⟨rank,wit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows c mc)
    obtain ⟨positive,smaller⟩ := Bool.and_eq_true_iff.mp rank
    exact ⟨ih c.1 (of_decide_eq_true smaller) positive,of_decide_eq_true wit⟩
  apply Erdos1052Binary764.prime_of_partial_order large dvd size
  intro q pr qF
  change q∣(ps.map (fun c=>c.1^c.2)).prod at qF
  obtain ⟨w,mw,dw⟩ := (Prime.dvd_prod_iff pr.prime).mp qF
  obtain ⟨c,mc,eqw⟩ := List.mem_map.mp mw
  subst w
  obtain ⟨cp,ex,gcd⟩ := info c mc
  have eq := (Nat.prime_dvd_prime_iff_eq pr cp).mp (pr.dvd_of_dvd_pow dw)
  subst q
  refine ⟨(a:ZMod n),by simpa only [Nat.cast_one] using F64ThirtyOne.eval_power top,?_⟩
  let v:=(power n a ((n-1)/c.1)).2
  have tr := F64ThirtyOne.square_trace a n ((n-1)/c.1).bits.reverse 0 1 (by simp)
  change (a:ZMod n)^(power n a ((n-1)/c.1)).1=(v:ZMod n) at tr
  rw [ex] at tr
  have repr : ((v+(n-1):ℕ):ZMod n)=(v:ZMod n)-1 := by
    rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ n),ZMod.natCast_self,Nat.cast_one]
    ring
  rw [tr,←repr]
  exact (ZMod.isUnit_iff_coprime _ _).mpr gcd
end FermatK4Pocklington

/- Prime divisors of the odd multiplier of the index-four binary exponent.
A two-block certificate only uses coprimality and a residue modulo three.
The exponent-five obstruction reuses the large prime and base 13 of
@survexman's merged #50014. -/
namespace FermatK4MultiplierWindow
open Finset FermatOddSources FermatBand7933 FermatActualExterior

structure Branch (n y m:ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  repeats : ∀r:ℕ,r∈({65537,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n
  lower : 40423≤y
  upper : y<17000000
  known : ∀r∈core,r∣n
  gap : ∀r:ℕ,r.Prime → r≠2 → r∣n → ¬r^2∣n → r<49468 → r∈core
  odd : Odd m
  exponent : n.factorization 2=16*m

private theorem two {n y m:ℕ} (h:Branch n y m) : 2∈n.primeFactors := by
  have nonzero : 1≤n.factorization 2 := by
    have := h.exponent
    have := Nat.odd_iff.mp h.odd
    omega
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.perfect.2.ne').mpr nonzero,h.perfect.2.ne'⟩

private theorem lift {n y m d:ℕ} (h:Branch n y m) (dm:d∣m) : 2^(16*d)+1∣shift n 2 := by
  obtain ⟨t,eq⟩ := dm
  have odd : Odd t := Nat.not_even_iff_odd.mp (fun e=>h.odd.not_two_dvd_nat
    (eq ▸ e.two_dvd.mul_left d))
  have lifted := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^(16*d)) 1
  simpa only [shift,h.exponent,eq,one_pow,←pow_mul,Nat.mul_assoc,add_comm (1:ℕ)] using lifted

def valid (d b:ℕ) : Bool :=
  let base:=2^(16*d)+1
  let c:=base/65537/b
  decide (b∣base ∧ c∣base ∧ b%3=2 ∧ c%3=2 ∧ b.Coprime (2*5*65537) ∧ c.Coprime (2*5*65537) ∧ b.Coprime c)

theorem split {n y m d b:ℕ} (h:Branch n y m) (ok:valid d b=true) : ¬d∣m := by
  intro dm
  let base:=2^(16*d)+1
  let c:=base/65537/b
  obtain ⟨bd,cd,br,cr,bc,cc,disj⟩ : b∣base ∧ c∣base ∧ b%3=2 ∧ c%3=2 ∧
      b.Coprime (2*5*65537) ∧ c.Coprime (2*5*65537) ∧ b.Coprime c := of_decide_eq_true ok
  have yl := h.lower
  have yb := FermatK4BinaryMultiplier.forced h.perfect h.repeats (by omega) h.known h.gap
    (two h) (bd.trans (lift h dm)) br bc
  have yc := FermatK4BinaryMultiplier.forced h.perfect h.repeats (by omega) h.known h.gap
    (two h) (cd.trans (lift h dm)) cr cc
  exact ((h.repeats y).mp (by simp)).1.not_dvd_one (disj.gcd_eq_one ▸ Nat.dvd_gcd yb yc)

private theorem forbidden {n y m p:ℕ} (h:Branch n y m) (prime:p.Prime) (nt:p≠2)
    (low:p<40423) (miss:p∉core) : p∉n.primeFactors := by
  intro mem
  have yl:=h.lower
  have ns : ¬p^2∣n := by
    intro sq
    have hit := (h.repeats p).mpr ⟨prime,nt,sq⟩
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with a|a <;> omega
  exact miss (h.gap p prime nt (Nat.dvd_of_mem_primeFactors mem) ns (by omega))

theorem small {n y m d q:ℕ} (h:Branch n y m) (prime:q.Prime) (nt:q≠2) (lo:q<40423)
    (absent:q∉core) (div:q∣2^(16*d)+1) : ¬d∣m := by
  intro dm
  exact forbidden h prime nt lo absent (mem_of_mem_erase
    (member h.perfect (two h) prime nt (div.trans (lift h dm))))

theorem shifted {n y m d q r:ℕ} (h:Branch n y m) (prime:q.Prime) (large:17000000≤q)
    (div:q∣2^(16*d)+1) (rp:r.Prime) (r2:r≠2) (rl:r<40423) (absent:r∉core) (rd:r∣q+1) :
    ¬d∣m := by
  intro dm
  have hy:=h.upper
  have qm := mem_of_mem_erase (member h.perfect (two h) prime (by omega) (div.trans (lift h dm)))
  have pos := prime.factorization_pos_of_dvd h.perfect.2.ne' (Nat.dvd_of_mem_primeFactors qm)
  have one : n.factorization q=1 := by
    by_contra! ne
    have bad := (h.repeats q).mpr ⟨prime,by omega,(prime.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr (by omega)⟩
    simp only [mem_insert,mem_singleton] at bad
    rcases bad with a|a <;> omega
  have edge : r∣shift n q := by simpa only [shift,one,pow_one,add_comm (1:ℕ)] using rd
  exact forbidden h rp r2 rl absent (mem_of_mem_erase (member h.perfect qm rp r2 edge))

end FermatK4MultiplierWindow

/- At index four, all primes dividing the odd multiplier are at least 101.
The listed input factors of the binary components are classical and are
drawn in part from the Cunningham tables. All primality and divisibility
checks, plus the necessary implication for an actual unitary perfect
number, are verified in this file. See #50014 and #47525 for earlier
exclusions with related prime powers or different repeated primes. -/
namespace FermatK4MultiplierPrimes
open FermatK4MultiplierWindow
open FermatBand7933 (core)
private theorem p6096383 : Nat.Prime 6096383 := by
  let accept (q:ℕ) := decide (q ∈ ([17029]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=6096383) (a:=2) (fs:=[(17029,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([17029]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  norm_num1
private theorem p8705299 : Nat.Prime 8705299 := by
  let accept (q:ℕ) := decide (q ∈ ([207269]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=8705299) (a:=2) (fs:=[(207269,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([207269]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  norm_num1
private theorem p172109017 : Nat.Prime 172109017 := by
  let accept (q:ℕ) := decide (q ∈ ([796801]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=172109017) (a:=2) (fs:=[(796801,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([796801]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  norm_num1
private theorem p3134061263 : Nat.Prime 3134061263 := by
  let accept (q:ℕ) := decide (q ∈ ([26501,2039]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=3134061263) (a:=2) (fs:=[(26501,1),(2039,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([26501,2039]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · norm_num1
  · norm_num1
private theorem p5851706579 : Nat.Prime 5851706579 := by
  let accept (q:ℕ) := decide (q ∈ ([172109017]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=5851706579) (a:=2) (fs:=[(172109017,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([172109017]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact p172109017
private theorem p12617730644839 : Nat.Prime 12617730644839 := by
  let accept (q:ℕ) := decide (q ∈ ([3134061263]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=12617730644839) (a:=2) (fs:=[(3134061263,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([3134061263]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact p3134061263
private theorem p44479210368001 : Nat.Prime 44479210368001 := by
  let accept (q:ℕ) := decide (q ∈ ([6096383,2]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=44479210368001) (a:=7) (fs:=[(6096383,1),(2,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([6096383,2]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact p6096383
  · norm_num1
private theorem p872056237387443473 : Nat.Prime 872056237387443473 := by
  let accept (q:ℕ) := decide (q ∈ ([5851706579]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=872056237387443473) (a:=2) (fs:=[(5851706579,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([5851706579]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact p5851706579
private theorem p12254213824961188411 : Nat.Prime 12254213824961188411 := by
  let accept (q:ℕ) := decide (q ∈ ([12617730644839]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=12254213824961188411) (a:=2) (fs:=[(12617730644839,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([12617730644839]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact p12617730644839
private theorem p477685305307595397511 : Nat.Prime 477685305307595397511 := by
  let accept (q:ℕ) := decide (q ∈ ([8705299,93427]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=477685305307595397511) (a:=2) (fs:=[(8705299,1),(93427,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([8705299,93427]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact p8705299
  · norm_num1
private theorem p73464178473865711374011713 : Nat.Prime 73464178473865711374011713 := by
  let accept (q:ℕ) := decide (q ∈ ([477685305307595397511]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=73464178473865711374011713) (a:=3) (fs:=[(477685305307595397511,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([477685305307595397511]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact p477685305307595397511
private theorem p507421419907334834410452157 : Nat.Prime 507421419907334834410452157 := by
  let accept (q:ℕ) := decide (q ∈ ([872056237387443473]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=507421419907334834410452157) (a:=2) (fs:=[(872056237387443473,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([872056237387443473]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact p872056237387443473
private theorem p33803203708913089579238660220728641 : Nat.Prime 33803203708913089579238660220728641 := by
  let accept (q:ℕ) := decide (q ∈ ([12254213824961188411]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=33803203708913089579238660220728641) (a:=3) (fs:=[(12254213824961188411,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([12254213824961188411]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact p12254213824961188411
private theorem p329206353952848706811958574981534811137 : Nat.Prime 329206353952848706811958574981534811137 := by
  let accept (q:ℕ) := decide (q ∈ ([507421419907334834410452157]:List ℕ))
  apply FermatK4Pocklington.node_sound (n:=329206353952848706811958574981534811137) (a:=3) (fs:=[(507421419907334834410452157,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q∈([507421419907334834410452157]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact p507421419907334834410452157
def splits : List (ℕ×ℕ) := [(7,449),(11,5304641),(13,23877647873),(17,5441),(19,7798338113),(23,76392570609857),(29,748264961),(31,251969),(37,31474859175390153735107856059776876864094488913562623409377402922304455233),(41,47402561),(43,2753),(47,4810716907835700161),(53,3408818505565834978224383921527937),(61,21251836487537653646842236161),(67,107201),(71,1131310334243254039205306375735433068430199247442881),(73,4673),(97,155201),(109,6977),(131,67073),(179,366593),(191,61121),(197,12998849),(229,14657),(241,1125953),(257,82241),(269,292673),(283,507137),(307,78593),(311,159233),(313,2904641),(347,44417),(389,1394177),(401,51329),(431,220673),(439,28097),(449,7040321),(463,29633),(479,153281),(571,13082753),(577,36929),(601,384641),(619,24284609),(641,697409),(677,216641),(691,9861953),(701,628097),(709,45377),(719,5199809),(757,48449),(787,201473),(809,103553),(823,1316801),(829,2440577),(887,113537),(929,1010753),(937,1139393),(967,14915009),(997,63809)]
def gaps : List (ℕ×ℕ) := [(3,193),(7,449),(17,5441),(31,5953),(41,7873),(43,2753),(73,4673),(83,15937),(109,6977)]
def shifts : List ℕ := [5,59,79,89]
private theorem splitOK : splits.all (fun r=>valid r.1 r.2)=true := by decide +kernel
private theorem gapOK : gaps.all (fun r=>FermatK4SmallPrime.check r.2 &&
  decide (r.2≠2 ∧ r.2<40423 ∧ r.2∉core ∧ r.2∣2^(16*r.1)+1))=true := by decide +kernel

theorem split_excluded {n y m d:ℕ} (h:Branch n y m) (mem:d∈splits.map Prod.fst) : ¬d∣m := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  exact split h (List.all_eq_true.mp splitOK r hr)

theorem gap_excluded {n y m d:ℕ} (h:Branch n y m) (mem:d∈gaps.map Prod.fst) : ¬d∣m := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  obtain ⟨pr,body⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp gapOK r hr)
  obtain ⟨ne,lo,absent,div⟩ := of_decide_eq_true body
  exact small h (FermatK4SmallPrime.sound pr) ne lo absent div

theorem shift_excluded {n y m d:ℕ} (h:Branch n y m) (mem:d∈shifts) : ¬d∣m := by
  simp only [shifts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact shifted (r:=61) h p44479210368001 (by decide) (by decide +kernel) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact shifted (r:=13) h p33803203708913089579238660220728641 (by decide) (by decide +kernel) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact shifted (r:=13) h p329206353952848706811958574981534811137 (by decide) (by decide +kernel) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact shifted (r:=29) h p73464178473865711374011713 (by decide) (by decide +kernel) (by norm_num1) (by decide) (by decide) (by decide) (by decide)

private theorem table : ∀i:Fin 101,i.val.Prime → i.val=2 ∨ i.val∈splits.map Prod.fst ∨
    i.val∈gaps.map Prod.fst ∨ i.val∈shifts := by decide +kernel

theorem least_prime {n y m p:ℕ} (h:Branch n y m) (pp:p.Prime) (d:p∣m) : 101≤p := by
  by_contra! small
  rcases table ⟨p,small⟩ pp with two|a|b|c
  · change p=2 at two
    exact h.odd.not_two_dvd_nat (two ▸ d)
  · exact split_excluded h a d
  · exact gap_excluded h b d
  · exact shift_excluded h c d

theorem lower_exponent {n y m:ℕ} (h:Branch n y m) (previous:48≤n.factorization 2) :
    1616≤n.factorization 2 := by
  have eq:=h.exponent
  have pr:=Nat.minFac_prime (by omega : m≠1)
  have high:=least_prime h pr (Nat.minFac_dvd m)
  have low:=Nat.minFac_le (by omega : 0 < m)
  omega

end FermatK4MultiplierPrimes
