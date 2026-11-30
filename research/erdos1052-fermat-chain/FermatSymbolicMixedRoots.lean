import FermatSymbolicCyclotomicPair
import FermatFixed8039BinaryBlocks

/-! The mixed layer supplies at least two ordinary primes. Its sole possible
exceptional prime is the partner and it occurs at most once. In either case,
after that possible copy has been removed, a single ordinary prime would
supply a forbidden small prime. Credits for the cyclotomic order and simple
exceptional valuation belong to @futurum-dev. -/
namespace FermatSymbolicMixedRoots
open Finset FermatFixed8039BinaryBlocks FermatSymbolicCyclotomicPair
open FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatActualExterior FermatOddSources FermatBand7933
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4 (other_index_prime exceptional_once cyclo_order double_cyclo_dvd)

theorem signed_order {p b d:ℕ} (od:Odd d) (hit:p∣b^d+1)
    (full:orderOf (b:ZMod p)=2*d) : orderOf (-(b:ZMod p))=d:=by
  have zero:((b:ZMod p)^d+1)=0:=by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
    (ZMod.natCast_eq_zero_iff _ _).mpr hit
  have direct:(-(b:ZMod p))^d=1:=by rw [od.neg_pow]; linear_combination -zero
  let s:=orderOf (-(b:ZMod p))
  have even:Even (2*s):=⟨s,by omega⟩
  have turn:(b:ZMod p)^(2*s)=1:=by
    rw [←even.neg_pow,mul_comm 2 s,pow_mul,pow_orderOf_eq_one,one_pow]
  have dvd:=orderOf_dvd_of_pow_eq_one turn
  rw [full] at dvd
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one direct)
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dvd)

noncomputable def ranked (n v d:ℕ):Finset ℕ:=by
  classical
  exact (roots n v).filter (fun p=>rank p=d)

theorem general {n m u v:ℕ} (h:Branch n v m) (dm:u*v∣m)
    (up:u.Prime) (u4:4 ≤ u) (uv:u<v) (vt:65537<v)
    (vb:v*17000000≤(65536-1)^3)
    (cert0:cert 20897 65536 u v 1 13369=true)
    (cert1:cert 13 65536 u v v 12=true) : 2 ≤ (ranked n v (u*v)).card:=by
  classical
  let idx:=u*v
  let V:=value 65536 (2*idx)
  have ds:0 < idx:=Nat.mul_pos up.pos (by omega)
  have uo:=up.odd_of_ne_two (by omega)
  have ns:¬u∣2:=fun dv=>by have:=Nat.le_of_dvd (by decide : 0 < 2) dv; omega
  have large:v*17000000 < V:=lower up u4 (by omega) (by decide) vb
  have divides:V∣65536^idx+1:=double_cyclo_dvd ds (by decide)
  have yp:=((h.repeats v).mp (by simp)).1
  have vo:=yp.odd_of_ne_two (by omega)
  have indexOdd:Odd idx:=uo.mul vo
  have nv:¬v∣2*u:=by
    intro vv
    rcases yp.dvd_mul.mp vv with dv|dv
    · have:=Nat.le_of_dvd (by decide : 0<2) dv; omega
    · exact (not_le.mpr uv) (Nat.le_of_dvd up.pos dv)
  have p16:(2:ℕ)^16=65536:=by decide
  have bin:V∣seed n:=divides.trans (by
    simpa only [idx,seed,shift,add_comm (1:ℕ),pow_mul,p16] using layer h dm)
  have sd:seed n∣2*n:=by
    rw [←total h.perfect]
    simpa only [seed,shift,add_comm] using dvd_prod_of_mem (shift n) (binary h)
  have vz:V≠0:=Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) large)
  have yn:v∣2*idx:=(dvd_mul_left v u).trans (dvd_mul_left idx 2)
  have one {p:ℕ} (pp:p.Prime) (pd:p∣V) (ne:p≠v) : p∈ranked n v idx:=by
    have root:=pd.trans divides
    have off:¬p∣65536:=fun dv=>pp.not_dvd_one
      ((Nat.dvd_add_iff_right (dvd_pow dv ds.ne')).mpr root)
    have greater:v<p:=other_index_prime pp yp ne.symm (by positivity : 2*idx≠0) off pd yn
    have size:65537<p:=lt_trans vt greater
    have nt:p≠2:=by omega
    have mem:=member h.perfect (binary h) pp nt (by simpa only [seed,shift,add_comm] using pd.trans bin)
    have reg:p∈ordinary n {65537,v}:=mem_filter.mpr ⟨mem,by simp [ne,size.ne']⟩
    have seeded:p∈roots n v:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨reg,fun c=>base_free h c (pd.trans bin)⟩,pd.trans bin⟩
    have no:¬p∣2*idx:=by
      intro dv
      rcases pp.dvd_mul.mp dv with two|rest
      · exact nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two)
      rcases pp.dvd_mul.mp rest with up|yp'
      · have le:=Nat.le_of_dvd (by omega : 0<u) up
        omega
      · exact ne ((Nat.prime_dvd_prime_iff_eq pp yp).mp yp')
    have ord:=cyclo_order pp (by positivity : 2*idx≠0) pd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ pp).mpr (Or.inr no)] at ord
    exact mem_filter.mpr ⟨seeded,signed_order indexOdd root ord⟩
  have sf:Squarefree V:=by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    have pd: p∣V:=(dvd_mul_right p p).trans sq
    by_cases eq:p=v
    · subst p
      have cap:=exceptional_once (by decide : 1<65536) (by positivity : 0<2*idx) yp vo yn pd
      change V.factorization v≤1 at cap
      have low:2 ≤ V.factorization v:=(yp.pow_dvd_iff_le_factorization vz).mp (by simpa only [pow_two] using sq)
      omega
    · have pm:=(mem_filter.mp (one pp pd eq)).1
      have om:p∈ordinary n {65537,v}:=(mem_sdiff.mp (mem_filter.mp pm).1).1
      have nt:=(prime om).2
      have dvd:p^2∣2*n:=by simpa only [pow_two] using sq.trans (bin.trans sd)
      have cop:=((Nat.coprime_primes pp Nat.prime_two).mpr nt).pow_left 2
      exact (mem_filter.mp om).2 ((h.repeats p).mpr ⟨pp,nt,cop.dvd_of_dvd_mul_left dvd⟩)
  let T:=V.primeFactors.erase v
  let z:=if v∈V.primeFactors then v else 1
  have entire:V=z*∏p∈T,p:=by
    have prod:=Nat.prod_primeFactors_of_squarefree sf
    by_cases hit:v∈V.primeFactors
    · simpa only [z,if_pos hit,T,mul_comm v,id_eq] using prod.symm.trans (prod_erase_mul _ id hit).symm
    · simpa only [z,if_neg hit,one_mul,T,erase_eq_of_notMem hit] using prod.symm
  have alt:z=v ∨ z=1:=by by_cases e:v∈V.primeFactors <;> simp [z,e]
  have lev:z ≤ v:=by rcases alt with eq|eq <;> omega
  have big:17000000 ≤ ∏p∈T,p:=by
    by_contra! low
    have fail:z*(∏p∈T,p)≤v*17000000:=Nat.mul_le_mul lev low.le
    rw [←entire] at fail
    exact (not_le.mpr large) fail
  have number:2 ≤ T.card:=by
    by_contra! small
    have np:T.Nonempty:=by
      by_contra miss
      rw [Finset.not_nonempty_iff_eq_empty.mp miss,prod_empty] at big
      omega
    obtain ⟨p,eq⟩:=card_eq_one.mp (by have:=card_pos.mpr np; omega : T.card=1)
    rw [eq,prod_singleton] at entire big
    have pm:p∈T:=eq ▸ mem_singleton_self _
    have vp:=mem_of_mem_erase pm
    have pp:=Nat.prime_of_mem_primeFactors vp
    have root:p∣2^(16*idx)+1:=by
      simpa only [pow_mul,show (2:ℕ)^16=65536 by decide] using (Nat.dvd_of_mem_primeFactors vp).trans divides
    rcases alt with veq|veq
    · rw [veq] at entire
      exact shifted h pp big root (by decide : Nat.Prime 13) (by decide) (by decide) (by decide) (quotient_test up yp ns nv cert1 entire) dm
    · rw [veq,one_mul] at entire
      exact shifted h pp big root (by norm_num1 : Nat.Prime 20897) (by decide) (by decide) (by decide)
        (quotient_test up yp ns nv cert0 (entire.trans (one_mul p).symm)) dm
  exact number.trans (card_le_card (fun _ pm=>one (Nat.prime_of_mem_primeFactors (mem_of_mem_erase pm))
    (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase pm)) (ne_of_mem_erase pm)))

end FermatSymbolicMixedRoots
#print axioms FermatSymbolicMixedRoots.signed_order
#print axioms FermatSymbolicMixedRoots.general
