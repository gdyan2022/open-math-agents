import FermatFixed8039Rows
import FermatFixed8039LayerResidues

/-! The odd half of the first dyadic layer at 65537 has at least two
distinct ordinary prime factors. Its twelve phase classes either hit
an absent small prime or duplicate one of the two known simple targets. -/
namespace FermatFixed8039LeastLayer
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatFixed8039Phase
open FermatActualExterior FermatOddSources FermatBand7933 FermatSquarefreeRow7933
open FermatFixed8039LayerResidues

def first (b k:ℕ):ℕ:=(b^(2^k)+1)/2

theorem twice {b:ℕ} (odd:Odd b) (k:ℕ):2*first b k=b^(2^k)+1:=by
  apply Nat.mul_div_cancel'
  have po:=Nat.odd_iff.mp (odd.pow (n:=2^k))
  omega

theorem missing_edge {n m p:ℕ} (h:Branch n y m) (po:p∈ordinary n {65537,y})
    (large:607<p) : ∀r∈targets,¬r∣p+1:=by
  have mp:=mem_of_mem_erase (mem_filter.mp po).1
  have pf {q:ℕ} (pr:q.Prime) (dv:q∣n):q∈n.primeFactors:=
    Nat.mem_primeFactors.mpr ⟨pr,dv,h.perfect.2.ne'⟩
  have sy (q:ℕ) (mem:q∈core) (pr:q.Prime) (q2:q≠2) (qy:q≠y) (qz:q≠65537):
      n.factorization q=1:=simple h (pf pr (h.known q mem)) q2 qy qz
  have simpleP:=simple h mp (prime po).2 (fun e=>(mem_filter.mp po).2 (by simp [e]))
    (fun e=>(mem_filter.mp po).2 (by simp [e]))
  have cur {q:ℕ} (dv:q∣p+1):q∣shift n p:=by
    simpa only [shift,simpleP,pow_one,add_comm (1:ℕ)] using dv
  have used {r c:ℕ} (rp:r.Prime) (cp:c.Prime) (rk:r∈core) (ck:c∈core)
      (r2:r≠2) (ry:r≠y) (rz:r≠65537) (c2:c≠2) (cy:c≠y) (cz:c≠65537)
      (cl:c ≤ 607) (old:r∣c+1) (dv:r∣p+1):False:=by
    have e:=unique h.perfect rp r2 (sy r rk rp r2 ry rz) mp (pf cp (h.known c ck)) (cur dv)
      (by simpa only [shift,sy c ck cp c2 cy cz,pow_one,add_comm (1:ℕ)] using old)
    omega
  have excluded {r:ℕ} (rp:r.Prime) (r2:r≠2) (low:r<40423) (miss:r∉core) (dv:r∣p+1):False:=
    absent h r2 low miss (mem_of_mem_erase (member h.perfect mp rp r2 (cur dv)))
  intro r hr dv
  simp only [targets,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact used (r:=7) (c:=223) (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dv
  · exact used (c:=607) (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dv
  · exact excluded (r:=61) (by norm_num1) (by decide) (by decide) (by decide) dv
  · exact excluded (r:=631) (by norm_num1) (by decide) (by decide) (by decide) dv
  · exact excluded (by norm_num1) (by decide) (by decide) (by decide) dv

theorem initial_gain {n m b M:ℕ} (h:Branch n y m) (mem:b∈({65537,y}:Finset ℕ))
    (g:FermatFixed8039Rows.Good n b M) (lb:1215≤b)
    (obstruction:∃w:ℕ,w.Coprime 2 ∧ w∣b^(2^(n.factorization b).factorization 2)+3 ∧
      ∀q∈ordinary n {65537,y},607<q → ¬w∣q+1) :
    2 ≤ (first b ((n.factorization b).factorization 2)).primeFactors.card:=by
  let f:=n.factorization b
  let k:=f.factorization 2
  let T:=first b k
  change 2 ≤ T.primeFactors.card
  have rep:=(h.repeats b).mp mem
  have ge:2 ≤ f:=(rep.1.pow_dvd_iff_le_factorization h.perfect.2.ne').mp rep.2.2
  let v:=ordCompl[2] f
  have split:2^k*v=f:=Nat.ordProj_mul_ordCompl_eq_self f 2
  have vo:Odd v:=Nat.not_even_iff_odd.mp (fun ev=>Nat.not_dvd_ordCompl Nat.prime_two (by omega : f≠0) ev.two_dvd)
  have shape:2*T=b^(2^k)+1:=twice (rep.1.odd_of_ne_two rep.2.1) k
  have full:2*half n b=b^f+1:=by
    have form:=g.2.2.1
    rw [Nat.prod_primeFactors_of_squarefree g.2.1] at form
    simpa only [shift,add_comm (1:ℕ)] using form.symm
  have td:T∣half n b:=by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    rw [shape,full,←split,pow_mul]
    simpa only [one_pow] using vo.nat_add_dvd_pow_add_pow (b^(2^k)) 1
  have sf:=g.2.1.squarefree_of_dvd td
  have lower:607<T:=by
    have vpos:1 ≤ 2^k:=Nat.one_le_two_pow
    have lb:=Nat.pow_le_pow_right (by omega : 0<b) vpos
    rw [pow_one] at lb
    omega
  have off:¬T.Prime:=by
    intro tp
    have zn:half n b≠0:=g.2.1.ne_zero
    have po: T∈ordinary n {65537,y}:=(mem_sdiff.mp (g.2.2.2.1 T (Nat.mem_primeFactors.mpr ⟨tp,td,zn⟩)).1).1
    obtain ⟨w,wc,dv,blocked⟩:=obstruction
    have fullw:w∣2*(T+1):=by
      have eq:2*(T+1)=b^(2^k)+3:=by omega
      rwa [eq]
    exact blocked T po lower (wc.dvd_of_dvd_mul_left fullw)
  by_contra! small
  obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd (by omega : T≠1)
  have pos:=Finset.card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pd,(by omega : T≠0)⟩⟩
  obtain ⟨t,eq⟩:=card_eq_one.mp (by omega : T.primeFactors.card=1)
  have tm:t∈T.primeFactors:=eq ▸ mem_singleton_self _
  have product:=Nat.prod_primeFactors_of_squarefree sf
  rw [eq,prod_singleton] at product
  exact off (product ▸ Nat.prime_of_mem_primeFactors tm)

theorem two {n m:ℕ} (h:Branch n y m) :
    let f:=n.factorization 65537
    let k:=f.factorization 2
    2 ≤ (first 65537 k).primeFactors.card:=by
  let f:=n.factorization 65537
  have rep:=(h.repeats 65537).mp (by simp)
  have ge:2 ≤ f:=(rep.1.pow_dvd_iff_le_factorization h.perfect.2.ne').mp rep.2.2
  have k13:13 ≤ f.factorization 2:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : f≠0)).mp
    (FermatFixed8039FixedPhase.phases h).1
  obtain ⟨w,wm,dv⟩:=cover k13
  have cop:∀r∈targets,r.Coprime 2:=by decide
  exact initial_gain h (by simp) (FermatFixed8039Rows.rows h).2 (by decide)
    ⟨w,cop w wm,dv,fun _ pm low=>missing_edge h pm low w wm⟩

end FermatFixed8039LeastLayer
#print axioms FermatFixed8039LeastLayer.two
