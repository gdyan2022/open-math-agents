import FermatFixed8039FixedPhase

/-! The four large surviving candidates in the small ordinary-source sieve
cannot be supplied by either repeated component. For 4503633986322433,
its order forces the partner exponent to be an odd multiple of 393216,
which would require the absent prime 786433 in the same shift. -/
namespace FermatFixed8039SourceRows
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatFixed8039Phase
open FermatOddSources (shift)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (excluded_residue)
open FermatK4LucasTable (power)

private theorem fast {r x e v:ℕ} (run:power r x e=(e,v)) : (x:ZMod r)^e=(v:ZMod r):=
  F64ThirtyOne.eval_power run

private theorem eqNeg {p x e:ℕ} (dvd:p∣x^e+1) : (x:ZMod p)^e = -1 :=
  eq_neg_of_add_eq_zero_left (by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
    (ZMod.natCast_eq_zero_iff _ _).mpr dvd)

theorem half_order {r x e h j:ℕ} (gr:2 < r) (odd:Odd h)
    (test:power r x (h*2^j)=(h*2^j,r-1)) (dvd:r∣x^e+1) :
    2^(j+1)∣e+2^j := by
  let u:ZMod r:=(x:ZMod r)^h
  have neg:(-1:ZMod r)≠1:=by
    intro eq
    have ze:(2:ZMod r)=0:=by linear_combination -eq
    have d: r∣2:=(ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using ze)
    exact (not_le_of_gt gr) (Nat.le_of_dvd (by decide) d)
  have stage:u^(2^j) = -1:=by
    dsimp only [u]
    rw [←pow_mul,fast test,Nat.cast_sub (by omega : 1 ≤ r),ZMod.natCast_self,Nat.cast_one,zero_sub]
  have actual:u^e = -1 := by
    dsimp only [u]
    rw [←pow_mul,Nat.mul_comm h e,pow_mul,eqNeg dvd,odd.neg_one_pow]
  have per:orderOf u=2^(j+1):=orderOf_eq_prime_pow (p:=2) (n:=j)
    (by rw [stage]; exact neg) (by rw [pow_succ,pow_mul,stage]; norm_num)
  exact per ▸ orderOf_dvd_of_pow_eq_one (show u^(e+2^j)=1 by rw [pow_add,actual,stage]; norm_num)

private theorem third {e:ℕ} (dv:4503633986322433∣y^e+1) : 3∣e:=by
  let p:ℕ:=4503633986322433
  let w:ZMod p:=(y:ZMod p)^1501211328774144
  have nz:w≠1:=by
    dsimp only [w]
    rw [fast (by decide +kernel : power p y 1501211328774144 = (1501211328774144,3329863504998529))]
    decide
  have cub:w^3=1:=by
    dsimp only [w]
    rw [←pow_mul,fast (by decide +kernel : power p y (1501211328774144*3)=(1501211328774144*3,1)),Nat.cast_one]
  have per:orderOf w=3:=by
    exact orderOf_eq_prime_pow (p:=3) (n:=0) (by simpa using nz) (by simpa using cub)
  have done:w^e=1:=by
    change ((y:ZMod p)^1501211328774144)^e=1
    rw [←pow_mul,Nat.mul_comm 1501211328774144 e,pow_mul,eqNeg dv]
    exact (by decide : Even 1501211328774144).neg_one_pow
  exact per ▸ orderOf_dvd_of_pow_eq_one done

def batch:Finset ℕ:={4503633986322433,5338909042606081,36028238675116033,37205548948193281}

private theorem excluded_393216 {n m:ℕ} (h:Branch n y m) :
    n.factorization y%786432≠393216:=by
  have own:=(h.repeats y).mp (by simp)
  have yn:y∣n:=(dvd_pow_self y (by decide : 2≠0)).trans own.2.2
  have absent786:¬786433∣n:=by
    intro yes
    have pr:Nat.Prime 786433:=by norm_num1
    have m786:=Nat.mem_primeFactors.mpr ⟨pr,yes,h.perfect.2.ne'⟩
    exact absent h (by decide : (11:ℕ)≠2) (by decide) (by decide)
      (step h m786 (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide))
  exact excluded_residue (q:=786433) (d:=393216) h.perfect own.1 yn (by decide)
    (by decide +kernel) absent786

private theorem combine {e:ℕ} (two:262144∣e+131072) (three:3∣e) : e%786432=393216:=by
  have d:262144∣e+393216:=by
    rw [show e+393216=e+131072+262144 by omega]
    exact dvd_add two (dvd_refl _)
  have both:786432∣e+393216:=(by decide : Nat.Coprime 3 262144).mul_dvd_of_dvd_of_dvd (dvd_add three (by decide)) d
  omega

theorem excluded {n m:ℕ} (h:Branch n y m) (p:ℕ) (hp:p∈batch) :
    ¬p∣shift n y ∧ ¬p∣shift n 65537 := by
  have y15:=FermatFixed8039Cross.excludes_middle h
  have y16:=FermatFixed8039Higher.partner_phase h
  obtain ⟨_,z15,z17⟩:=FermatFixed8039FixedPhase.phases h
  have b3:=excluded_393216 h
  simp only [batch,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · constructor
    · intro dv
      have r:4503633986322433∣y^n.factorization y+1:=by simpa only [shift,add_comm (1:ℕ)] using dv
      have c:=half_order (j:=17) (h:=17180000253) (by decide) (by decide) (by decide +kernel) r
      change 262144∣n.factorization y+131072 at c
      exact b3 (combine c (third r))
    · intro dv
      have r:4503633986322433∣65537^n.factorization 65537+1:=by simpa only [shift,add_comm (1:ℕ)] using dv
      have c:=half_order (j:=17) (h:=17180000253) (by decide) (by decide) (by decide +kernel) r
      change 262144∣n.factorization 65537+131072 at c
      omega
  · constructor
    · intro dv
      have r:5338909042606081∣y^n.factorization y+1:=by simpa only [shift,add_comm (1:ℕ)] using dv
      have c:=half_order (j:=15) (h:=81465286905) (by decide) (by decide) (by decide +kernel) r
      change 65536∣n.factorization y+32768 at c
      omega
    · intro dv
      have r:5338909042606081∣65537^n.factorization 65537+1:=by simpa only [shift,add_comm (1:ℕ)] using dv
      have c:=half_order (j:=15) (h:=81465286905) (by decide) (by decide) (by decide +kernel) r
      change 65536∣n.factorization 65537+32768 at c
      omega
  · constructor
    · intro dv
      have r:36028238675116033∣y^n.factorization y+1:=by simpa only [shift,add_comm (1:ℕ)] using dv
      have c:=half_order (j:=14) (h:=549747294237) (by decide) (by decide) (by decide +kernel) r
      change 32768∣n.factorization y+16384 at c
      omega
    · intro dv
      have r:36028238675116033∣65537^n.factorization 65537+1:=by simpa only [shift,add_comm (1:ℕ)] using dv
      have c:=half_order (j:=15) (h:=549747294237) (by decide) (by decide) (by decide +kernel) r
      change 65536∣n.factorization 65537+32768 at c
      omega
  · constructor
    · intro dv
      have r:37205548948193281∣y^n.factorization y+1:=by simpa only [shift,add_comm (1:ℕ)] using dv
      have c:=half_order (j:=15) (h:=567711623355) (by decide) (by decide) (by decide +kernel) r
      change 65536∣n.factorization y+32768 at c
      omega
    · intro dv
      have r:37205548948193281∣65537^n.factorization 65537+1:=by simpa only [shift,add_comm (1:ℕ)] using dv
      have c:=half_order (j:=15) (h:=567711623355) (by decide) (by decide) (by decide +kernel) r
      change 65536∣n.factorization 65537+32768 at c
      omega

end FermatFixed8039SourceRows
#print axioms FermatFixed8039SourceRows.half_order
#print axioms FermatFixed8039SourceRows.excluded
