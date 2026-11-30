import FermatDistantRepeatedLayers
import FermatSmoothSevenBounds

/-! Nontrivial odd divisors of either repeated exponent force larger
primes than the universal bound for the first block. -/
namespace FermatRepeatedTotientWindow
open Finset Polynomial FermatK4MultiplierWindow FermatBinaryPartition
open FermatFixed8039Phase (y)
open FermatSquarefreeRow7933 (half)
open FermatFixed8039Rows (Good)
open FermatFixed8039DivisorCount (oddPart)
open FermatFixed8039LayerSuccessor (block)
open FermatSymbolicCyclotomicPair (value)
open FermatWindowRankByPrefix FermatAdaptiveSeparation

theorem lower {b d A D:ℕ} (big:2^(A+1)≤b) (dp:1<d) (room:D≤A*(2*d).totient):
    2^D<block b d:=by
  have power:0<(2:ℕ)^A:=Nat.two_pow_pos _
  rw [pow_succ] at big
  have before:2^D≤(b-1)^(2*d).totient:=by
    calc 2^D≤2^(A*(2*d).totient):=Nat.pow_le_pow_right (by decide) room
         _=(2^A)^(2*d).totient:=pow_mul _ _ _
         _≤(b-1)^(2*d).totient:=Nat.pow_le_pow_left (by omega) _
  rw [block,if_neg (by omega : d≠1)]
  exact before.trans_lt (sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=b) (by omega) (by omega))

theorem nontrivial {n m x M W D L J:ℕ} (h:Branch n y m) (rep:x∈({65537,y}:Finset ℕ)) (g:Good n x M)
    (base:2^L≤x) (mult:2^J∣n.factorization x) (pos:0<L*2^J) (room:D≤2*(L*2^J-1))
    (frac:∃N den:ℕ,0<den ∧ den≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N den):
    ((oddPart (n.factorization x)).divisors.erase 1).card≤((half n x).primeFactors.filter (fun p=>W<p)).card:=by
  apply FermatDistantRepeatedLayers.selected h rep g base mult (erase_subset _ _) _ frac
  intro d dm b top
  have no:=ne_of_mem_erase dm
  have dp:=Nat.pos_of_mem_divisors (mem_of_mem_erase dm)
  have two:2≤(2*d).totient:=by
    by_contra! sm
    have dv:=Nat.dvd_two_of_totient_le_one (by omega : 0<2*d) (by omega : (2*d).totient≤1)
    have:=Nat.le_of_dvd (by decide : 0<2) dv
    omega
  apply lower (A:=L*2^J-1) (by rwa [Nat.sub_add_cancel pos]) (by omega)
  exact room.trans (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ two)

set_option maxRecDepth 10000 in
theorem fixed {n m:ℕ} (h:Branch n y m):
    ((oddPart (n.factorization 65537)).divisors.erase 1).card≤((half n 65537).primeFactors.filter (fun p=>10^49<p)).card:=by
  have cap:FermatSmoothSevenGrid.count 163 11 8≤1562:=by decide +kernel
  have frac:=FermatSmoothSevenGrid.fraction (W:=10^49) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cap
  exact nontrivial (L:=16) (J:=13) h (by simp) (FermatFixed8039Rows.fixed_refined h)
    (by decide) (FermatFixed8039FixedPhase.phases h).1 (by decide) (by decide) frac

set_option maxRecDepth 10000 in
theorem partner {n m:ℕ} (h:Branch n y m):
    ((oddPart (n.factorization y)).divisors.erase 1).card≤((half n y).primeFactors.filter (fun p=>10^92<p)).card:=by
  have cap:FermatSmoothSevenGrid.count 306 20 15≤8207:=by decide +kernel
  have frac:=FermatSmoothSevenGrid.fraction (W:=10^92) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cap
  exact nontrivial (L:=20) (J:=16) h (by simp) (FermatFixed8039Rows.rows h).1
    (by decide) (FermatFixed8039Higher.partner_phase h) (by decide) (by decide) frac
end FermatRepeatedTotientWindow
#print axioms FermatRepeatedTotientWindow.nontrivial
#print axioms FermatRepeatedTotientWindow.fixed
#print axioms FermatRepeatedTotientWindow.partner
