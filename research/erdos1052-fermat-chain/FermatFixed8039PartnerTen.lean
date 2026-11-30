import FermatFixed8039PartnerPhases
import FermatFixed8039Nine

/-! When the partner's first layer splits, both repeated-prime components
gain one extra ordinary prime beyond their odd-divisor counts. -/
namespace FermatFixed8039PartnerTen
open Finset FermatK4MultiplierWindow FermatFixed8039Phase FermatFixed8039LeastLayer
open FermatFixed8039PartnerPhases FermatOddSources FermatSquarefreeRow7933
open FermatFixed8039DivisorCount FermatActualExterior FermatBinaryPartition

theorem partner {n m:ℕ} (h:Branch n y m) (condition:covered ((n.factorization y).factorization 2)) :
    (oddPart (n.factorization y)).divisors.card+1 ≤ (half n y).primeFactors.card:=by
  let e:=n.factorization y
  let k:=e.factorization 2
  let v:=2^k
  let t:=oddPart e
  have eq:v*t=e:=Nat.ordProj_mul_ordCompl_eq_self e 2
  obtain ⟨yp,_,sq⟩:=(h.repeats y).mp (by simp)
  have ge:2≤e:=(yp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
  have op:Odd t:=Nat.not_even_iff_odd.mp (fun d=>Nat.not_dvd_ordCompl Nat.prime_two (by omega : e≠0) d.two_dvd)
  have high:16 ≤ k:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : e≠0)).mp
    (FermatFixed8039Higher.partner_phase h)
  have v2:2 ≤ v:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)
  have g:=(FermatFixed8039Rows.rows h).1
  have form:y^(v*t)+1=2*half n y:=by
    have ff:=g.2.2.1
    rw [Nat.prod_primeFactors_of_squarefree g.2.1] at ff
    rw [eq]
    simpa only [shift,add_comm (1:ℕ)] using ff
  have initial:=twice (by decide : Odd y) k
  have dv:first y k∣half n y:=by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    rw [initial,←form,pow_mul]
    simpa only [one_pow] using op.nat_add_dvd_pow_add_pow (y^v) 1
  have combined:=FermatFixed8039LayerBonus.with_first (by decide : 3≤y) (by decide) v2 op form initial.symm dv
  have two:=FermatFixed8039PartnerPhases.first_two h condition
  change 2 ≤ (first y k).primeFactors.card at two
  change t.divisors.card+1 ≤ _
  omega

theorem both_rows {n m W:ℕ} (h:Branch n y m) (condition:covered ((n.factorization y).factorization 2))
    (cut:∀p∈ordinary n {65537,y},p≤W →
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    (roots n y).card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+2 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  have cy:=partner h condition
  have cz:=FermatFixed8039LayerBonus.bonus h
  have rt:=row_total h cut
  omega

theorem ten {n m W:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (condition:covered ((n.factorization y).factorization 2))
    (cut:∀p∈ordinary n {65537,y},p≤W →
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    10 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  have pos {q:ℕ} (mem:q∈({65537,y}:Finset ℕ)) :
      0 < (oddPart (n.factorization q)).divisors.card:=by
    obtain ⟨qp,_,sq⟩:=(h.repeats q).mp mem
    have e:2 ≤ n.factorization q:=(qp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
    have v:0 < oddPart (n.factorization q):=Nat.ordCompl_pos 2 (by omega)
    exact card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.ne'⟩⟩
  have cy:=pos (q:=y) (by simp)
  have cz:=pos (q:=65537) (by simp)
  have six:=FermatFixed8039MixedCount.six_binary h bad
  have all:=both_rows h condition cut
  omega

end FermatFixed8039PartnerTen
#print axioms FermatFixed8039PartnerTen.both_rows
#print axioms FermatFixed8039PartnerTen.ten
