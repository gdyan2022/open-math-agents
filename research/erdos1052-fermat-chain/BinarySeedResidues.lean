import LowBinaryRankBounds
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A partner that is 2 modulo 3 cannot divide the binary component.
After all copies of the partner are removed from the exponent multiplier,
the smaller binary layer contains 65537 and the partner exactly once.
Its remaining cofactor would require another such partner. -/
namespace FermatMinorityPartnerFree
open Finset FermatOddSources FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition

private theorem strip {p m : ℕ} (pp : p.Prime) (mp : 0 < m) (hit : p∣2^(16*m)+1) :
    ∃u : ℕ, u∣m ∧ 0 < u ∧ ¬p∣u ∧ p∣2^(16*u)+1 := by
  let k:=m.factorization p
  let u:=m/p^k
  have split : u*p^k=m := by simpa only [Nat.mul_comm] using Nat.ordProj_mul_ordCompl_eq_self m p
  have um : u∣m := ⟨p^k,split.symm⟩
  have up : 0 < u := Nat.pos_of_dvd_of_pos um mp
  have off : ¬p∣u := Nat.not_dvd_ordCompl pp mp.ne'
  let _ : Fact p.Prime:=⟨pp⟩
  have frob (x : ZMod p) (e : ℕ) : x^(p^e)=x := by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  refine ⟨u,um,up,off,?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  rw [←split,←Nat.mul_assoc] at eq
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_mul,frob] using eq

private theorem no_second {p y c d v : ℕ} (pp : p.Prime) (vn : v≠0) (one : v.factorization p=1)
    (div : d∣v) (fac : d=p*y*c) : ¬p∣c := by
  rintro ⟨s,cs⟩
  have sq : p^2∣d := ⟨y*s,by rw [fac,cs]; ring⟩
  have ge : 2 ≤ v.factorization p := (pp.pow_dvd_iff_le_factorization vn).mp (sq.trans div)
  rw [one] at ge
  exact (by decide : ¬(2:ℕ) ≤ 1) ge

private theorem residue {y c : ℕ} (yr : y%3=2) (lr : (65537*y*c)%3=2) : c%3=2 := by
  have coeff : (65537*y)%3=1 := by rw [Nat.mul_mod,yr]
  simpa only [Nat.mul_mod (65537*y) c,coeff,one_mul,Nat.mod_mod] using lr

theorem off {n y m : ℕ} (h : Branch n y m) (ne : y≠65537) (minor : y%3=2) :
    ¬y∣seed n := by
  intro root
  have yp := ((h.repeats y).mp (by simp)).1
  have zp := ((h.repeats 65537).mp (by simp)).1
  have yl := h.lower
  have original : y∣2^(16*m)+1 := by simpa only [seed,h.exponent] using root
  obtain ⟨u,um,up,off,ur⟩ := strip yp h.odd.pos original
  let L:ℕ:=2^(16*u)+1
  have odd := Nat.not_even_iff_odd.mp (fun even=>h.odd.not_two_dvd_nat (even.two_dvd.trans um))
  have zr : 65537∣L := by
    simpa only [L,pow_mul,show (2:ℕ)^16=65536 by decide,one_pow] using odd.nat_add_dvd_pow_add_pow 65536 1
  have both := ((Nat.coprime_primes zp yp).mpr ne.symm).mul_dvd_of_dvd_of_dvd zr ur
  obtain ⟨c,fac⟩ := both
  have cd : c∣L := fac ▸ dvd_mul_left _ _
  have ldiv : L∣shift n 2 := layer h um
  have full : L∣seed n := by simpa only [seed,shift,add_comm (1:ℕ)] using ldiv
  have n2 : ¬2∣c := by
    intro yes
    have two := yes.trans cd
    have exp : 2∣2^(16*u) := dvd_pow_self 2 (Nat.mul_pos (by decide) up).ne'
    exact (by decide : ¬(2:ℕ)∣1) ((Nat.dvd_add_right exp).mp two)
  have mod15 : L ≡ 2 [MOD 15] := by
    have at16 : (2:ℕ)^16 ≡ 1 [MOD 15] := by decide
    simpa only [L,pow_mul,one_pow] using (at16.pow u).add_right 1
  have five : L%5=2 := mod15.of_dvd (by decide : 5∣15)
  have n5 : ¬5∣c := fun yes=>(by decide : (2:ℕ)≠0) (five.symm.trans (Nat.mod_eq_zero_of_dvd (yes.trans cd)))
  have nz : ¬65537∣c := no_second zp (by unfold seed; positivity) (FermatBinaryPartitionExact.fixed h) full fac
  have cr : c%3=2 := by
    have lr : L%3=2 := mod15.of_dvd (by decide : 3∣15)
    exact residue minor (fac ▸ lr)
  have cop : c.Coprime (2*5*65537) := Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr n2).symm,
     ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5).symm⟩,
     (zp.coprime_iff_not_dvd.mpr nz).symm⟩
  obtain ⟨v,cv⟩ := FermatK4BinaryMultiplier.forced h.perfect h.repeats ((by decide : 25000 ≤ 40423).trans yl) h.known h.gap
    (binary h) (cd.trans ldiv) cr cop
  have sq : y^2∣L := ⟨65537*v,by rw [fac,cv]; ring⟩
  have noexp : ¬y∣16*u := fun dv=>(yp.dvd_mul.mp dv).elim
    (fun yes=>(not_le_of_gt ((by decide : 16 < 40423).trans_le yl)) (Nat.le_of_dvd (by decide) yes)) off
  have gt : 2 < y := (by decide : 2 < 40423).trans_le yl
  have congr := FermatBinaryLiftActual.wieferich_from_square yp gt noexp
    (fun yes=>(not_le_of_gt gt) (Nat.le_of_dvd (by decide : 0 < 2) yes)) sq
  exact FermatBinaryLiftTable.window h.lower h.upper (FermatExceptionalBase.binary_residue yp gt.ne' original) congr

theorem squarefree {n y m : ℕ} (h : Branch n y m) (minor : y%3=2) : Squarefree (seed n) := by
  by_contra bad
  obtain ⟨u,mult,ne,_,root⟩ := FermatBinaryLiftActual.necessary h (fun _=>FermatBinaryLiftTable.window) bad
  have um : u∣m := mult ▸ dvd_mul_left _ _
  have full := root.trans (layer h um)
  exact off h ne minor (by simpa only [seed,shift,add_comm (1:ℕ)] using full)

end FermatMinorityPartnerFree

/-! A prime factor of the binary component is one modulo 64.
The first divisibility by 32 makes two a quadratic residue. -/
namespace FermatBinaryCongruences
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition

theorem residue64 {p m:ℕ} (hp:p.Prime) (p2:p≠2) (div:p∣2^(16*m)+1) : 64∣p-1 := by
  let _ : Fact p.Prime:=⟨hp⟩
  have prev:=FermatExceptionalBase.binary_residue hp p2 div
  have pp:=hp.two_le
  obtain ⟨s,eq⟩:=(ZMod.exists_sq_eq_two_iff p2).mpr (Or.inl (by omega))
  let x:=s^m
  have half:x^32 = -1:=by
    have zero:(((2^(16*m)+1:ℕ):ZMod p))=0:=(ZMod.natCast_eq_zero_iff _ _).mpr div
    push_cast at zero
    have neg:((2:ZMod p)^(16*m))= -1:=eq_neg_of_add_eq_zero_left zero
    have sq:s^2=2:=by simpa only [pow_two] using eq.symm
    calc x^32 = s^(m*32) := (pow_mul _ _ _).symm
         _ = (s^2)^(16*m) := by rw [←pow_mul]; congr 1 <;> omega
         _ = -1 := by rw [sq,neg]
  have xn:x≠0:=by
    intro z
    rw [z,zero_pow (by decide : 32≠0)] at half
    exact one_ne_zero (neg_eq_zero.mp half.symm)
  have diff:(-1:ZMod p)≠1:=by
    intro v
    have z:(2:ZMod p)=0:=by linear_combination -v
    have dvd:p∣2:=(ZMod.natCast_eq_zero_iff _ _).mp z
    exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dvd)
  have order:orderOf x=64:=by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [show 64=32*2 by decide,pow_mul,half]; norm_num
    · intro q qp div
      obtain rfl: q=2 := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
        (qp.dvd_of_dvd_pow (show q∣2^6 from div))
      simpa only [show (64:ℕ)/2=32 by decide,half] using diff
  exact order ▸ ZMod.orderOf_dvd_card_sub_one xn

theorem other_residue {n y m p:ℕ} (h:Branch n y m) (hp:p.Prime) (fresh:p≠65537)
    (pd:p∣seed n) (minor:y%3=2 → y≠65537 → ¬y∣seed n) : p%192=1 := by
  have yl:=h.lower
  have even:=dvd_pow_self 2 (by have :=h.exponent; have :=h.odd.pos; omega : n.factorization 2≠0)
  have p2:p≠2:=by intro same; subst p; unfold seed at pd; omega
  have br:=residue64 hp p2 (by simpa only [seed,h.exponent] using pd)
  have pl:=hp.two_le
  have three:p%3=1:=by
    by_cases same:p=y
    · subst p
      have n3:¬3∣y:=fun d=>by
        have eq:3=y:=(Nat.prime_dvd_prime_iff_eq (by decide) hp).mp d
        omega
      by_contra bad
      exact minor (by omega) fresh pd
    have mem:=EarlierPairArithmetic.FermatOddSources.member h.perfect (binary h) hp p2
      (by simpa only [seed,EarlierPairArithmetic.FermatOddSources.shift,add_comm] using pd)
    have ord:p∈EarlierPairArithmetic.FermatActualExterior.ordinary n {65537,y}:=
      mem_filter.mpr ⟨mem,by simp [fresh,same]⟩
    have pair:∀q∈({65537,y}:Finset ℕ),25000≤q:=by
      intro q qm
      simp only [mem_insert,mem_singleton] at qm
      rcases qm with a|a <;> omega
    obtain ⟨_,small,large⟩:=FermatTwoEven7933.ordinary_data h.perfect h.repeats pair h.known h.gap
    apply large p ord
    by_contra! lt
    exact base_free h (small p ord lt) pd
  omega

theorem single_block {n y m d b:ℕ} (h:Branch n y m) (bd:b∣2^(16*d)+1)
    (res:b%3=2) (off:¬65537∣b) (minor:y%3=2 → y≠65537 → ¬y∣seed n) : ¬d∣m := by
  intro dm
  obtain ⟨p,pp,pb,pr⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 b res
  have pd:p∣seed n:=by
    have bin:=FermatK4CutoffPrimes.layer h dm
    exact pb.trans (bd.trans (by simpa only [seed,FermatOddSources.shift,add_comm] using bin))
  have fresh:p≠65537:=fun e=>off (e ▸ pb)
  have :=other_residue h pp fresh pd minor
  omega

end FermatBinaryCongruences

namespace FermatBinaryCongruences
open FermatK4MultiplierWindow FermatBinaryPartition

theorem other_prime {n y m p:ℕ} (h:Branch n y m) (hp:p.Prime) (ne:p≠65537) (pd:p∣seed n) :
    p%192=1 := other_residue h hp ne pd (fun minority off=>FermatMinorityPartnerFree.off h off minority)

theorem exclude_index {n y m d b:ℕ} (h:Branch n y m) (bd:b∣2^(16*d)+1) (res:b%3=2) (off:¬65537∣b) :
    ¬d∣m := single_block h bd res off (fun minority ne=>FermatMinorityPartnerFree.off h ne minority)

end FermatBinaryCongruences
