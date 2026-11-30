import FermatSymbolicMixedRoots

/-! After removing the possible copy of the largest prime in the index,
the remaining squarefree factors have that exact signed order. -/
namespace FermatBinaryOrdinaryPart
open Finset FermatSymbolicCyclotomicPair FermatSymbolicMixedRoots
open FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatActualExterior FermatOddSources FermatBand7933
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4 (other_index_prime exceptional_once cyclo_order double_cyclo_dvd)

theorem product {n m v d:ℕ} (h:Branch n v m) (dm:d∣m) (od:Odd d) (vd:v∣d) (vt:65537<v)
    (maximal:∀p:ℕ,p.Prime → p∣d → p≤v) :
    ∃T:Finset ℕ,T⊆ranked n v d ∧ value 65536 (2*d)=
      (if v∣value 65536 (2*d) then v else 1)*(∏p∈T,p):=by
  classical
  let V:=value 65536 (2*d)
  have ds:=od.pos
  have yp:=((h.repeats v).mp (by simp)).1
  have vo:=yp.odd_of_ne_two (by omega)
  have yn:v∣2*d:=vd.trans (dvd_mul_left d 2)
  have divides:V∣65536^d+1:=double_cyclo_dvd ds (by decide)
  have bin:V∣seed n:=divides.trans (by
    simpa only [seed,shift,add_comm (1:ℕ),pow_mul,show (2:ℕ)^16=65536 by decide] using layer h dm)
  have sd:seed n∣2*n:=by
    rw [←total h.perfect]
    simpa only [seed,shift,add_comm] using dvd_prod_of_mem (shift n) (binary h)
  have vz:V≠0:=by
    intro e
    have zero:0∣65536^d+1:=e ▸ divides
    exact Nat.succ_ne_zero _ (Nat.zero_dvd.mp zero)
  have one {p:ℕ} (pp:p.Prime) (pd:p∣V) (ne:p≠v) : p∈ranked n v d:=by
    have root:=pd.trans divides
    have off:¬p∣65536:=fun dv=>pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow dv ds.ne')).mpr root)
    have greater:v<p:=other_index_prime pp yp ne.symm (by positivity : 2*d≠0) off pd yn
    have size:65537<p:=lt_trans vt greater
    have nt:p≠2:=by omega
    have mem:=member h.perfect (binary h) pp nt (by simpa only [seed,shift,add_comm] using pd.trans bin)
    have reg:p∈ordinary n {65537,v}:=mem_filter.mpr ⟨mem,by simp [ne,size.ne']⟩
    have seeded:p∈roots n v:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨reg,fun c=>base_free h c (pd.trans bin)⟩,pd.trans bin⟩
    have no:¬p∣2*d:=by
      intro dv
      rcases pp.dvd_mul.mp dv with two|rest
      · exact nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two)
      · exact (not_le_of_gt greater) (maximal p pp rest)
    have ord:=cyclo_order pp (by positivity : 2*d≠0) pd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ pp).mpr (Or.inr no)] at ord
    exact mem_filter.mpr ⟨seeded,signed_order od root ord⟩
  have sf:Squarefree V:=by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    have pd:p∣V:=(dvd_mul_right p p).trans sq
    by_cases eq:p=v
    · subst p
      have cap:=exceptional_once (by decide : 1<65536) (by positivity : 0<2*d) yp vo yn pd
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
  refine ⟨T,fun p pm=>one (Nat.prime_of_mem_primeFactors (mem_of_mem_erase pm))
    (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase pm)) (ne_of_mem_erase pm),?_⟩
  change V=(if v∣V then v else 1)*(∏p∈T,p)
  have all:=Nat.prod_primeFactors_of_squarefree sf
  by_cases hit:v∣V
  · have pm:=Nat.mem_primeFactors.mpr ⟨yp,hit,vz⟩
    simpa only [if_pos hit,T,mul_comm v,id_eq] using all.symm.trans (prod_erase_mul _ id pm).symm
  · have pm:v∉V.primeFactors:=fun e=>hit (Nat.dvd_of_mem_primeFactors e)
    simpa only [if_neg hit,one_mul,T,erase_eq_of_notMem pm] using all.symm

theorem index_off {n d p v:ℕ} (pm:p∈ranked n v d) (vd:v∣d) (big:2<v) : ¬v∣p+1:=by
  have ord:=mem_filter.mp pm
  have po:p∈ordinary n {65537,v}:=(mem_sdiff.mp (mem_filter.mp ord.1).1).1
  obtain ⟨pp,nt⟩:=prime po
  let _ : Fact p.Prime:=⟨pp⟩
  have nz: (-(65536:ZMod p))≠0:=by
    intro z
    have div:p∣65536:=(ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_ofNat] using neg_eq_zero.mp z)
    exact nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow (show p∣2^16 from div)))
  have dv:=ZMod.orderOf_dvd_card_sub_one nz
  change FermatFixed8039BinaryBlocks.rank p∣p-1 at dv
  rw [ord.2] at dv
  have pre:=vd.trans dv
  intro plus
  have ge:=pp.two_le
  rw [show p+1=(p-1)+2 by omega] at plus
  exact (not_le_of_gt big) (Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_right pre).mp plus))

theorem select {z V a:ℕ} {T:Finset ℕ} (shape:V=a*∏p∈T,p)
    (distinct:(V:ZMod z)^2≠(a:ZMod z)^2) : ∃p∈T,¬z∣p+1:=by
  by_contra! all
  have each (p:ℕ) (pm:p∈T):(p:ZMod z)^2=1:=by
    have zero:=(ZMod.natCast_eq_zero_iff _ _).mpr (all p pm)
    have minus:(p:ZMod z) = -1:=eq_neg_of_add_eq_zero_left (by simpa only [Nat.cast_add,Nat.cast_one] using zero)
    rw [minus]; norm_num
  have sq:((∏p∈T,p:ℕ):ZMod z)^2=1:=by
    rw [Nat.cast_prod,←Finset.prod_pow]
    exact prod_eq_one each
  apply distinct
  rw [shape,Nat.cast_mul,mul_pow,sq,mul_one]

end FermatBinaryOrdinaryPart
#print axioms FermatBinaryOrdinaryPart.product
#print axioms FermatBinaryOrdinaryPart.index_off
#print axioms FermatBinaryOrdinaryPart.select
