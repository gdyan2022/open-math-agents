import FermatFixed8039EscapingChild
import FermatFixed8039Nine

/-! Ten ordinary primes above a covered window, for all partner
exponent phases. The case of a single partner prime gives a fourth,
distinct source and an additional prime above the window. -/
namespace FermatFixed8039UnconditionalTen
open Finset FermatFixed8039Phase FermatK4MultiplierWindow FermatK4CutoffPrimes
open FermatBinaryPartition FermatActualExterior FermatBand7933 FermatOddSources
open FermatFixed8039Rows FermatSquarefreeRow7933 FermatFixed8039DivisorCount

private theorem shift_part {n x M p:ℕ} (g:Good n x M) (hp:p∈(half n x).primeFactors) :
    p∣shift n x:=by
  have form:=g.2.2.1
  rw [Nat.prod_primeFactors_of_squarefree g.2.1] at form
  rw [form]
  exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2

private theorem off_other {n x M p v:ℕ} (g:Good n x M) (pm:p∈(half n x).primeFactors)
    (vm:v∈n.primeFactors) (ne:v≠x) : ¬p∣shift n v:=by
  intro d
  have both:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors pm) d
  rw [(g.2.2.2.2 v vm ne).gcd_eq_one] at both
  exact (Nat.prime_of_mem_primeFactors pm).not_dvd_one both

theorem additional {n m W:ℕ} {E:Finset ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (subE:E⊆(outside n y).filter (fun p=>W<p))
    (off:∀p∈E,¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    (roots n y).card+(half n y).primeFactors.card+(half n 65537).primeFactors.card+E.card ≤
      ((outside n y).filter (fun p=>W<p)).card:=by
  classical
  obtain ⟨gy,gz⟩:=rows h
  let B:=roots n y
  let Y:=(half n y).primeFactors
  let Z:=(half n 65537).primeFactors
  let F:=(outside n y).filter (fun p=>W<p)
  have zn:65537∈n.primeFactors:=by
    obtain ⟨pr,_,sq⟩:=(h.repeats 65537).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self 65537 (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  have dB {p:ℕ} (pm:p∈B):p∣shift n 2:=by
    simpa only [seed,shift,add_comm (1:ℕ)] using (mem_filter.mp pm).2
  have byz:Disjoint B (Y∪Z):=Finset.disjoint_left.mpr (by
    intro p hb hz
    rcases mem_union.mp hz with hy|hz
    · exact off_other gy hy (binary h) (by decide) (dB hb)
    · exact off_other gz hz (binary h) (by decide) (dB hb))
  have yz:Disjoint Y Z:=Finset.disjoint_left.mpr (by
    intro p hy hz
    exact off_other gy hy zn (by decide) (shift_part gz hz))
  have sub:B∪(Y∪Z)⊆F\E:=by
    intro p hp
    have both:p∈outside n y ∧ (p∣seed n ∨ p∣shift n y ∨ p∣shift n 65537):=by
      rcases mem_union.mp hp with hb|other
      · exact ⟨(mem_filter.mp hb).1,Or.inl (mem_filter.mp hb).2⟩
      rcases mem_union.mp other with hy|hz
      · exact ⟨(gy.2.2.2.1 p hy).1,Or.inr (Or.inl (shift_part gy hy))⟩
      · exact ⟨(gz.2.2.2.1 p hz).1,Or.inr (Or.inr (shift_part gz hz))⟩
    have escape (u:¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537):False:=
      both.2.elim u.1 (fun d=>d.elim u.2.1 u.2.2)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨both.1,by
      by_contra! low
      exact escape (cut p (mem_sdiff.mp both.1).1 low)⟩,fun pe=>escape (off p pe)⟩
  have cnt:=card_le_card sub
  rw [card_union_of_disjoint byz,card_union_of_disjoint yz] at cnt
  have plus:(F\E).card+E.card=F.card:=Finset.card_sdiff_add_card_eq_card subE
  change B.card+Y.card+Z.card+E.card ≤ F.card
  omega

private theorem extra {n m W r:ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (hr:r∈outside n y) (high:W<r) (off:¬r∣seed n ∧ ¬r∣shift n y ∧ ¬r∣shift n 65537) :
    (roots n y).card+(half n y).primeFactors.card+(half n 65537).primeFactors.card+1 ≤
      ((outside n y).filter (fun p=>W<p)).card:=by
  have sub:({r}:Finset ℕ)⊆(outside n y).filter (fun p=>W<p):=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨hr,high⟩)
  simpa only [card_singleton] using additional h cut sub (fun p pm=>mem_singleton.mp pm ▸ off)

theorem extra_source {n m W H L Q e:ℕ} {S:Finset ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L)
    (cap:H*L≤1300000) (qo:Q∈ordinary n {65537,y}) (ep:0<e) (epower:65536∣e) (form:y^e+1=2*Q) :
    (roots n y).card+(half n y).primeFactors.card+(half n 65537).primeFactors.card+1 ≤
      ((outside n y).filter (fun p=>W<p)).card:=by
  have beyond:∃p∈ordinary n {65537,y},W<p ∧ 19423<p ∧ p∣shift n Q:=by
    by_cases ge:19423≤W
    · obtain ⟨p,pm,hi,hit⟩:=FermatFixed8039EscapingChild.component (g:=1300000) h qo ep epower form cover size bits cap (by decide)
      exact ⟨p,pm,hi,ge.trans_lt hi,hit⟩
    · obtain ⟨p,pm,hi,hit⟩:=FermatFixed8039EscapingChild.component (g:=1300000) (W:=19423) (H:=19424)
          (L:=15) (S:=range 19424) h qo ep epower form (fun p _ low=>mem_range.mpr (by omega))
          (by simp) (by decide) (by decide) (by decide)
      exact ⟨p,pm,by omega,hi,hit⟩
  obtain ⟨p,pm,high,above,hit⟩:=beyond
  have po:p∈outside n y:=mem_sdiff.mpr ⟨pm,fun bad=>(not_le_of_gt above)
    ((show ∀i∈core,i≤19423 by decide) _ bad)⟩
  have qp:=mem_of_mem_erase (mem_filter.mp qo).1
  have pp:=mem_of_mem_erase (mem_filter.mp pm).1
  have one:=simple h pp (ne_of_mem_erase (mem_filter.mp pm).1)
    (fun e=>(mem_filter.mp pm).2 (by simp [e])) (fun e=>(mem_filter.mp pm).2 (by simp [e]))
  have q2:=ne_of_mem_erase (mem_filter.mp qo).1
  have neq {t:ℕ} (tm:t∈({65537,y}:Finset ℕ)):Q≠t:=fun v=>(mem_filter.mp qo).2 (v ▸ tm)
  have rep {t:ℕ} (tm:t∈({65537,y}:Finset ℕ)):t∈n.primeFactors:=by
    obtain ⟨pr,_,sq⟩:=(h.repeats t).mp tm
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self t (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  have off {t:ℕ} (tm:t∈n.primeFactors) (ne:Q≠t) : ¬p∣shift n t:=fun dv=>
    ne (unique h.perfect (prime pm).1 (prime pm).2 one qp tm hit dv)
  have bin:¬p∣seed n:=fun d=>off (binary h) q2 (by simpa only [shift,seed,add_comm (1:ℕ)] using d)
  exact extra h cut po high ⟨bin,off (rep (by simp)) (neq (by simp)),off (rep (by simp)) (neq (by simp))⟩

theorem ten {n m W H L:ℕ} {S:Finset ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (cut:∀p∈ordinary n {65537,y},p≤W →
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L)
    (cap:H*L≤1300000) : 10 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  let Q:=half n y
  have gy:=(rows h).1
  have cy:0<Q.primeFactors.card:=by
    obtain ⟨yp,_,ys⟩:=(h.repeats y).mp (by simp)
    have ep:2 ≤ n.factorization y:=(yp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp ys
    have v:0 < oddPart (n.factorization y):=Nat.ordCompl_pos 2 (by omega)
    have nz:0<(oddPart (n.factorization y)).divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.ne'⟩⟩
    exact nz.trans_le (one_row h gy (by simp) (by decide) ((by decide : 2∣65536).trans (FermatFixed8039Higher.partner_phase h)))
  have cz:2≤(half n 65537).primeFactors.card:=by
    obtain ⟨zp,_,zs⟩:=(h.repeats 65537).mp (by simp)
    have ep:2≤n.factorization 65537:=(zp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp zs
    have v:0<oddPart (n.factorization 65537):=Nat.ordCompl_pos 2 (by omega)
    have nz:0<(oddPart (n.factorization 65537)).divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.ne'⟩⟩
    have cnt:=FermatFixed8039LayerBonus.bonus h
    omega
  have cb:=FermatFixed8039MixedCount.six_binary h bad
  by_cases two:2≤Q.primeFactors.card
  · have base:=row_total h cut
    change (roots n y).card+Q.primeFactors.card+(half n 65537).primeFactors.card ≤ _ at base
    omega
  have pq:Q.Prime:=by
    obtain ⟨p,eq⟩:=card_eq_one.mp (by omega : Q.primeFactors.card=1)
    have pm:p∈Q.primeFactors:=eq ▸ mem_singleton_self _
    have product:=Nat.prod_primeFactors_of_squarefree (show Squarefree Q from gy.2.1)
    rw [eq,prod_singleton] at product
    exact product ▸ Nat.prime_of_mem_primeFactors pm
  have qin:Q∈(half n y).primeFactors:=Nat.mem_primeFactors.mpr ⟨pq,dvd_rfl,pq.ne_zero⟩
  have qo:Q∈ordinary n {65537,y}:=(mem_sdiff.mp (gy.2.2.2.1 Q qin).1).1
  obtain ⟨yp,_,ys⟩:=(h.repeats y).mp (by simp)
  have ev:2≤n.factorization y:=(yp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp ys
  have form:y^(n.factorization y)+1=2*Q:=by
    have f:=gy.2.2.1
    rw [Nat.prod_primeFactors_of_squarefree gy.2.1] at f
    simpa only [Q,shift,add_comm (1:ℕ)] using f
  have cnt:=extra_source h cut cover size bits cap qo (Nat.zero_lt_two.trans_le ev)
    (FermatFixed8039Higher.partner_phase h) form
  change (roots n y).card+Q.primeFactors.card+(half n 65537).primeFactors.card+1 ≤ _ at cnt
  omega

end FermatFixed8039UnconditionalTen
#print axioms FermatFixed8039UnconditionalTen.extra_source

#print axioms FermatFixed8039UnconditionalTen.ten
