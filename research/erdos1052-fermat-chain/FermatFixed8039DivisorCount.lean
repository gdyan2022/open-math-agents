import FermatFixed8039Rows
import BinaryPrimitiveLayers

/-! Count the distinct ordinary primes supplied by the binary row and by the
two repeated odd primes. The primitive divisors for odd bases come from
@futurum-dev's R2.H1.R3.H1.R4; BinaryPrimitiveLayers gives the binary count.
The cutoff hypothesis in `above` concerns only the three named shifts. -/
namespace FermatFixed8039DivisorCount
open Finset FermatSquarefreeRow7933 FermatOddSources FermatFixed8039Rows
open FermatFixed8039Phase FermatK4MultiplierWindow FermatK4CutoffPrimes
open FermatBinaryPartition FermatActualExterior

def oddPart (e:ℕ) := ordCompl[2] e

theorem half_count {x e T:ℕ} (base:3≤x) (odd:Odd x) (ep:0 < e)
    (even:2∣e) (form:x^e+1=2*T) :
    (oddPart e).divisors.card≤T.primeFactors.card := by
  classical
  let v:=2^e.factorization 2
  have split:v*oddPart e=e:=Nat.ordProj_mul_ordCompl_eq_self e 2
  have vo:Odd (oddPart e):=Nat.not_even_iff_odd.mp
    (fun ev=>Nat.not_dvd_ordCompl Nat.prime_two ep.ne' ev.two_dvd)
  have vp:2 ≤ v:=by
    have ge:=Nat.prime_two.factorization_pos_of_dvd ep.ne' even
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ e.factorization 2 from ge)
  have nz:T≠0:=by intro eq; simp [eq] at form
  have witness (d:ℕ) (hd:d∈(oddPart e).divisors) :
      ∃ p∈T.primeFactors,orderOf (x:ZMod p)=2*(v*d) := by
    have dp:=Nat.pos_of_mem_divisors hd
    obtain ⟨p,pp,nt,root,ord⟩:=
      OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.primitive_odd_shift base odd
        (vp.trans (Nat.le_mul_of_pos_right v dp))
    obtain ⟨k,hk⟩:=Nat.dvd_of_mem_divisors hd
    have ko:Odd k:=Nat.not_even_iff_odd.mp
      (fun ev=>vo.not_two_dvd_nat (hk ▸ ev.two_dvd.mul_left d))
    have eq:e=(v*d)*k:=by rw [←split,hk,Nat.mul_assoc]
    have full:p∣2*T:=by
      rw [←form,eq,pow_mul]
      exact root.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (x^(v*d)) 1)
    have div: p∣T:=(pp.dvd_mul.mp full).resolve_left
      (fun h=>nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨pp,div,nz⟩,ord⟩
  let f (d:ℕ) := if h:d∈(oddPart e).divisors then (witness d h).choose else 0
  have facts {d:ℕ} (h:d∈(oddPart e).divisors) :
      f d∈T.primeFactors ∧ orderOf (x:ZMod (f d))=2*(v*d):=by
    rw [show f d=(witness d h).choose from dif_pos h]
    exact (witness d h).choose_spec
  apply card_le_card_of_injOn f (fun _ hd=>(facts hd).1)
  intro i hi j hj same
  have a:=(facts hi).2
  have b:=(facts hj).2
  rw [same] at a
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) (by omega)

private theorem binary_count {n m:ℕ} (h:Branch n y m) :
    m.divisors.card≤(roots n y).card+2 := by
  have all:(seed n).primeFactors⊆insert 65537 (insert y (roots n y)):=by
    intro p hp
    have pd:=Nat.dvd_of_mem_primeFactors hp
    by_cases z:p=65537
    · simp [z]
    by_cases t:p=y
    · simp [t]
    have nt:p≠2:=by
      rintro rfl
      have := dvd_pow_self 2 (show n.factorization 2≠0 by have:=h.exponent; have:=h.odd.pos; omega)
      unfold seed at pd
      omega
    have mem:=member h.perfect (binary h) (Nat.prime_of_mem_primeFactors hp) nt
      (by simpa only [seed,shift,add_comm (1:ℕ)] using pd)
    have po:p∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem,by simp [z,t]⟩
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨po,fun c=>base_free h c pd⟩,pd⟩))
  have cap:=(FermatPrimitiveBinaryLayers.divisor_count h).trans (card_le_card all)
  have a:=card_insert_le 65537 (insert y (roots n y))
  have b:=card_insert_le y (roots n y)
  omega

private theorem row_form {n x M:ℕ} (g:Good n x M) : shift n x=2*half n x:=by
  simpa only [Nat.prod_primeFactors_of_squarefree g.2.1] using g.2.2.1

private theorem apart {n x M p t:ℕ} (g:Good n x M) (hp:p∈(half n x).primeFactors)
    (ht:t∈n.primeFactors) (ne:t≠x) : ¬p∣shift n t:=by
  intro div
  have a:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) div
  rw [(g.2.2.2.2 t ht ne).gcd_eq_one] at a
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one a

theorem one_row {n m x M:ℕ} (h:Branch n y m) (g:Good n x M) (rep:x∈({65537,y}:Finset ℕ))
      (base:3≤x) (ev:2∣n.factorization x) :
      (oddPart (n.factorization x)).divisors.card≤(half n x).primeFactors.card:=by
    obtain ⟨pr,nt,sq⟩:=(h.repeats x).mp rep
    have pos:2 ≤ n.factorization x:=(pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
    exact half_count base (pr.odd_of_ne_two nt) (by omega) ev
      (by simpa only [shift,add_comm (1:ℕ)] using row_form g)

theorem row_total {n m W:ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W →
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    (roots n y).card+(half n y).primeFactors.card+(half n 65537).primeFactors.card ≤
        ((outside n y).filter (fun p=>W<p)).card:=by
  classical
  obtain ⟨gy,gz⟩:=rows h
  let B:=roots n y
  let Y:=(half n y).primeFactors
  let Z:=(half n 65537).primeFactors
  have zn:65537∈n.primeFactors:=by
    obtain ⟨pr,_,sq⟩:=(h.repeats 65537).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self 65537 (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  have divides {x M p:ℕ} (g:Good n x M) (pm:p∈(half n x).primeFactors) : p∣shift n x:=by
    rw [row_form g]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors pm) 2
  have binary_dvd {p:ℕ} (pm:p∈B):p∣shift n 2:=by
    simpa only [seed,shift,add_comm (1:ℕ)] using (mem_filter.mp pm).2
  have byz:Disjoint B (Y∪Z):=Finset.disjoint_left.mpr (by
    intro p hb hz
    rcases mem_union.mp hz with hy|hz
    · exact apart gy hy (binary h) (by decide) (binary_dvd hb)
    · exact apart gz hz (binary h) (by decide) (binary_dvd hb))
  have yz:Disjoint Y Z:=Finset.disjoint_left.mpr (by
    intro p hy hz
    exact apart gy hy zn (by decide) (divides gz hz))
  have sub:B∪(Y∪Z)⊆(outside n y).filter (fun p=>W<p):=by
    intro p hp
    have place:p∈outside n y ∧ (p∣seed n ∨ p∣shift n y ∨ p∣shift n 65537):=by
      rcases mem_union.mp hp with hb|other
      · exact ⟨(mem_filter.mp hb).1,Or.inl (mem_filter.mp hb).2⟩
      rcases mem_union.mp other with hy|hz
      · exact ⟨(gy.2.2.2.1 p hy).1,Or.inr (Or.inl (divides gy hy))⟩
      · exact ⟨(gz.2.2.2.1 p hz).1,Or.inr (Or.inr (divides gz hz))⟩
    refine mem_filter.mpr ⟨place.1,?_⟩
    by_contra! small
    obtain ⟨b,u,v⟩:=cut p (mem_sdiff.mp place.1).1 small
    exact place.2.elim b (fun c=>c.elim u v)
  have cap:=card_le_card sub
  rw [card_union_of_disjoint byz,card_union_of_disjoint yz] at cap
  simpa only [add_assoc] using cap

theorem packing {n m W:ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W →
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    (roots n y).card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card ≤
        ((outside n y).filter (fun p=>W<p)).card:=by
  obtain ⟨gy,gz⟩:=rows h
  have yc:=one_row h gy (by simp) (by decide) ((by decide : 2∣65536).trans (FermatFixed8039Higher.partner_phase h))
  have zc:=one_row h gz (by simp) (by decide) ((by decide : 2∣1024).trans (FermatFixed8039Higher.fixed_phase h))
  have all:=row_total h cut
  omega

theorem above {n m W:ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W →
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    m.divisors.card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card ≤
        ((outside n y).filter (fun p=>W<p)).card+2:=by
  have:=packing h cut
  have:=binary_count h
  omega

end FermatFixed8039DivisorCount
#print axioms FermatFixed8039DivisorCount.half_count
#print axioms FermatFixed8039DivisorCount.above

#print axioms FermatFixed8039DivisorCount.row_total
