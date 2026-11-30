import FermatFixed8039DoubleLayers
import FermatFixed8039CleanRoots

/-! Children of distinct ordinary binary roots are distinct from one
another and from the successors used to double the partner layers. -/
namespace FermatFixed8039BinaryChildrenCount
open Finset FermatFixed8039Phase FermatK4MultiplierWindow FermatK4CutoffPrimes
open FermatBinaryPartition FermatActualExterior FermatOddSources FermatBand7933
open FermatSquarefreeRow7933 FermatFixed8039DivisorCount FermatFixed8039BinaryBlocks

theorem rank {n m W H L q₁ q₂ p₁ p₂:ℕ} {S:Finset ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L) (cap:H*L≤1300000)
    (q1:q₁∈roots n y) (q2:q₂∈roots n y) (diff:q₁≠q₂)
    (p1:p₁∈outside n y) (p2:p₂∈outside n y)
    (big1:W<p₁) (big2:W<p₂) (a:p₁∣q₁+1) (b:p₂∣q₂+1) :
    (roots n y).card+2*(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+3 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  classical
  let D:Finset ℕ:={p₁,p₂}
  have gy:=(FermatFixed8039Rows.rows h).1
  have ordinaryQ {q:ℕ} (qm:q∈roots n y):q∈ordinary n {65537,y}:=(mem_sdiff.mp (mem_filter.mp qm).1).1
  have pf {p:ℕ} (pm:p∈ordinary n {65537,y}):p∈n.primeFactors:=mem_of_mem_erase (mem_filter.mp pm).1
  have e1 {p:ℕ} (pm:p∈ordinary n {65537,y}):n.factorization p=1:=
    simple h (pf pm) (ne_of_mem_erase (mem_filter.mp pm).1)
      (fun e=>(mem_filter.mp pm).2 (by simp [e])) (fun e=>(mem_filter.mp pm).2 (by simp [e]))
  have rep {r:ℕ} (rm:r∈({65537,y}:Finset ℕ)):r∈n.primeFactors:=by
    obtain ⟨rp,_,sq⟩:=(h.repeats r).mp rm
    exact Nat.mem_primeFactors.mpr ⟨rp,(dvd_pow_self r (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  have natShift {q r:ℕ} (qo:q∈ordinary n {65537,y}) (edge:r∣q+1):r∣shift n q:=by
    simpa only [shift,e1 qo,pow_one,add_comm (1:ℕ)] using edge
  have origin {p q s:ℕ} (pm:p∈outside n y) (qm:q∈roots n y) (sm:s∈n.primeFactors)
      (hit:p∣q+1) (other:p∣shift n s):q=s:=by
    have po:=(mem_sdiff.mp pm).1
    exact unique h.perfect (prime po).1 (prime po).2 (e1 po) (pf (ordinaryQ qm)) sm
      (natShift (ordinaryQ qm) hit) other
  have different:p₁≠p₂:=fun e=>diff (origin p1 q1 (pf (ordinaryQ q2)) a (e ▸ natShift (ordinaryQ q2) b))
  have rootOff {q:ℕ} (qm:q∈roots n y):q∉(half n y).primeFactors:=by
    intro mem
    have bin:q∣shift n 2:=by simpa only [seed,shift,add_comm (1:ℕ)] using (mem_filter.mp qm).2
    have common:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors mem) bin
    rw [(gy.2.2.2.2 2 (binary h) (by decide)).gcd_eq_one] at common
    exact (prime (ordinaryQ qm)).1.not_dvd_one common
  have pair {p:ℕ} (pm:p∈D):∃q∈roots n y,p∈outside n y ∧ W<p ∧ p∣q+1:=by
    rcases mem_insert.mp pm with eq|eq
    · exact eq ▸ ⟨q₁,q1,p1,big1,a⟩
    · exact (mem_singleton.mp eq) ▸ ⟨q₂,q2,p2,big2,b⟩
  have sub:D⊆(outside n y).filter (fun p=>W<p):=by
    intro p pm
    obtain ⟨_,_,po,big,_⟩:=pair pm
    exact mem_filter.mpr ⟨po,big⟩
  have off:∀p∈D,¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537:=by
    intro p pm
    obtain ⟨q,qm,po,_,hit⟩:=pair pm
    have qo:=ordinaryQ qm
    have ne {r:ℕ} (rm:r∈({65537,y}:Finset ℕ)):q≠r:=fun e=>(mem_filter.mp qo).2 (e ▸ rm)
    refine ⟨fun s=>(prime qo).2 (origin po qm (binary h) hit ?_),fun s=>ne (by simp) (origin po qm (rep (by simp)) hit s),
      fun s=>ne (by simp) (origin po qm (rep (by simp)) hit s)⟩
    simpa only [seed,shift,add_comm (1:ℕ)] using s
  have other:∀p∈D,∀u∈(half n y).primeFactors,¬p∣shift n u:=by
    intro p pm u um ud
    obtain ⟨q,qm,po,_,hit⟩:=pair pm
    have uo:u∈ordinary n {65537,y}:=(mem_sdiff.mp (gy.2.2.2.1 u um).1).1
    exact rootOff qm ((origin po qm (pf uo) hit ud) ▸ um)
  have all:=FermatFixed8039DoubleLayers.count_with_extra h cut cover size bits cap sub off other
  have card:D.card=2:=card_pair different
  omega

theorem twelve {n m W H L:ℕ} {S:Finset ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (cut:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L) (cap:H*L≤1300000)
    (wide:19423≤W)
    (children:∀d:ℕ,d=y ∨ d=8039*y → ∀q∈pool n d, (¬y∣q+1 ∧ ¬65537∣q+1) →
      ∃p∈ordinary n {65537,y}, W<p ∧ p∣q+1) :
    12 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  obtain ⟨q₁,m1,q₂,m2,ne,c1,c2⟩:=FermatFixed8039CleanRoots.paired h bad
  obtain ⟨p₁,p1,b1,e1⟩:=children y (Or.inl rfl) q₁ m1 c1
  obtain ⟨p₂,p2,b2,e2⟩:=children _ (Or.inr rfl) q₂ m2 c2
  have ext {p:ℕ} (pm:p∈ordinary n {65537,y}) (big:W<p):p∈outside n y:=
    mem_sdiff.mpr ⟨pm,fun mc=>(not_le_of_gt (wide.trans_lt big)) ((show ∀r∈core,r≤19423 by decide) _ mc)⟩
  have all:=rank h cut cover size bits cap (mem_filter.mp m1).1 (mem_filter.mp m2).1 ne
    (ext p1 b1) (ext p2 b2) b1 b2 e1 e2
  have pos {p:ℕ} (pm:p∈({65537,y}:Finset ℕ)) : 0<(oddPart (n.factorization p)).divisors.card:=by
    obtain ⟨pr,_,sq⟩:=(h.repeats p).mp pm
    have ep:2≤n.factorization p:=(pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
    have op:0<oddPart (n.factorization p):=Nat.ordCompl_pos 2 (by omega)
    exact card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,op.ne'⟩⟩
  have ycount:=pos (p:=y) (by simp)
  have zcount:=pos (p:=65537) (by simp)
  have six:=FermatFixed8039MixedCount.six_binary h bad
  omega

end FermatFixed8039BinaryChildrenCount
#print axioms FermatFixed8039BinaryChildrenCount.rank
#print axioms FermatFixed8039BinaryChildrenCount.twelve
