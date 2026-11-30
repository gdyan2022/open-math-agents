import BinaryPartnerFrontier
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! An ordinary prime outside the core is generated from its smaller
ordinary children, each used once, and powers of the three repeated
components. Bounded products certify the completeness of a proposed pool. -/
namespace FermatOrdinaryPool
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatActualExterior FermatBand7933
open FermatOddSources
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.SquareComponent (boundedSubsetProduct)

def products (cap : ℕ) (L : List ℕ) : List ℕ :=
  L.foldr (fun q rest=>rest ++ ((rest.map (q * ·)).filter (· ≤ cap))) [1]

private theorem member_data {n y p : ℕ} (hp : p∈ordinary n {65537,y}) :
    p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y := by
  obtain ⟨inOdd,miss⟩:=mem_filter.mp hp
  simp only [mem_insert,mem_singleton,not_or] at miss
  exact ⟨mem_of_mem_erase inOdd,(mem_erase.mp inOdd).1,miss⟩

private theorem ord_mem {n y p : ℕ} (hp : p∈n.primeFactors) (nt : p≠2)
    (nz : p≠65537) (ny : p≠y) : p∈ordinary n {65537,y} :=
  mem_filter.mpr ⟨mem_erase.mpr ⟨nt,hp⟩,by simp [nz,ny]⟩

private def slots : Finset ℕ := {223,7933,19423}
private def usedSlots : Finset ℕ := {3,5,7,19,31,607,3967}

private theorem exterior_child {n y m p r : ℕ} (h : Branch n y m)
    (source : p∈ordinary n {65537,y}) (far : p∉core) (child : r∈ordinary n {65537,y})
    (inCore : r∈core) (edge : r∣p+1) : r∈slots := by
  have parts : ∀v∈core,v∈usedSlots ∨ v∈slots := by decide +kernel
  rcases parts r inCore with used|good
  · have old : ∀v∈usedSlots,∃c∈core,v∣c+1 := by decide +kernel
    obtain ⟨c,hc,cs⟩:=old _ used
    obtain ⟨pm,p2,pz,py⟩:=member_data source
    obtain ⟨rm,r2,rz,ry⟩:=member_data child
    obtain ⟨cm,c2,cz,cy⟩:=member_data (FermatBinaryPartition.base h hc)
    have eq := FermatOddSources.unique h.perfect (Nat.prime_of_mem_primeFactors rm) r2
      (simple h rm r2 ry rz) pm cm
      (by simpa only [shift,simple h pm p2 py pz,pow_one,add_comm (1:ℕ)] using edge)
      (by simpa only [shift,simple h cm c2 cy cz,pow_one,add_comm (1:ℕ)] using cs)
    exact False.elim (far (eq ▸ hc))
  · exact good

theorem decomposition {n y m p B : ℕ} (h : Branch n y m) (ne : y≠65537)
    (hp : p∈ordinary n {65537,y}) (out : p∉core) (cap : p≤B) (L : List ℕ)
    (prior : ∀q : ℕ, q<p → q∈ordinary n {65537,y} → q∉core → q∈L) :
    ∃i a b d : ℕ, 0 < i ∧ p+1=2^i*65537^a*y^b*d ∧
      d∈products ((B+1)/2) ([223,7933,19423]++L) := by
  obtain ⟨pm,p2,pz,py⟩:=member_data hp
  have pp:=Nat.prime_of_mem_primeFactors pm
  have even : 2∣p+1 := (pp.odd_of_ne_two p2).add_one.two_dvd
  have vl : p+1≠0 := by omega
  let K : Finset ℕ := {2,65537,y}
  let D := (p+1).primeFactors\K
  have data {r : ℕ} (hr : r∈D) : r.Prime ∧ r≠2 ∧ r≠65537 ∧ r≠y ∧ r∣p+1 := by
    obtain ⟨mem,off⟩:=mem_sdiff.mp hr
    simp only [K,mem_insert,mem_singleton,not_or] at off
    exact ⟨Nat.prime_of_mem_primeFactors mem,off.1,off.2.1,off.2.2,Nat.dvd_of_mem_primeFactors mem⟩
  have one (r : ℕ) (hr : r∈D) : (p+1).factorization r=1 := by
    obtain ⟨rp,r2,rz,ry,rd⟩:=data hr
    have pos:=rp.factorization_pos_of_dvd vl rd
    by_contra bad
    have sq := (rp.pow_dvd_iff_le_factorization vl).mpr (by omega : 2 ≤ (p+1).factorization r)
    have comp : p+1∣2*n := by
      rw [←FermatOddSources.total h.perfect]
      simpa only [shift,simple h pm p2 py pz,pow_one,add_comm (1:ℕ)] using
        dvd_prod_of_mem (shift n) pm
    have rd2 : ¬ r∣2 := fun dv=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
    have sn := (rp.coprime_iff_not_dvd.mpr rd2).pow_left 2 |>.dvd_of_dvd_mul_left (sq.trans comp)
    have mem := (h.repeats r).mpr ⟨rp,r2,sn⟩
    simpa only [mem_insert,mem_singleton,rz,ry,or_self] using mem
  have covered (r : ℕ) (hr : r∈D) : r∈([223,7933,19423]++L : List ℕ) := by
    obtain ⟨rp,r2,rz,ry,rd⟩:=data hr
    have ord := ord_mem (y:=y) (step h pm p2 py pz rp r2 rd) r2 rz ry
    by_cases coreR : r∈core
    · have hit:=exterior_child h hp out ord coreR rd
      apply List.mem_append_left
      simpa only [slots,mem_insert,mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hit
    · have cop := (Nat.coprime_primes Nat.prime_two rp).mpr r2.symm
      have low := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even rd)
      have rlo:=rp.two_le
      exact List.mem_append_right _ (prior r (by omega) ord coreR)
  let f (r : ℕ) := r^(p+1).factorization r
  have inc : (p+1).primeFactors ⊆ K∪D := by
    intro r hr
    by_cases m:r∈K
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hr,m⟩)
  have ext : (∏r∈(p+1).primeFactors,f r)=∏r∈K∪D,f r := by
    apply Finset.prod_subset inc
    intro r _ off
    have z : (p+1).factorization r=0 := by
      by_cases rp : r.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun d=>off (Nat.mem_primeFactors.mpr ⟨rp,d,vl⟩))
      · exact Nat.factorization_eq_zero_of_not_prime _ rp
    simp [f,z]
  have sep : Disjoint K D := Finset.disjoint_left.mpr (fun _ mk md=>(mem_sdiff.mp md).2 mk)
  have weights : (∏r∈D,f r)=∏r∈D,r := prod_congr rfl (fun r hr=>by simp [f,one r hr])
  have yl:=h.lower
  have y2 : 2≠y := by omega
  have ids : (∏r∈K,f r)=2^(p+1).factorization 2*65537^(p+1).factorization 65537*y^(p+1).factorization y := by
    simp [K,prod_insert,ne.symm,y2,f,mul_assoc]
  have eq := Nat.prod_primeFactors_pow_factorization vl
  change p+1=∏r∈(p+1).primeFactors,f r at eq
  rw [ext,prod_union sep,weights,ids] at eq
  have ip:=Nat.prime_two.factorization_pos_of_dvd vl even
  have zp : 0<65537^(p+1).factorization 65537 := by positivity
  have yp : 0<y^(p+1).factorization y := pow_pos (by omega) _
  have two := Nat.pow_le_pow_right (by decide : 0<2) ip
  have coeff : 2 ≤ 2^(p+1).factorization 2*65537^(p+1).factorization 65537*y^(p+1).factorization y := by
    simpa using Nat.mul_le_mul (Nat.mul_le_mul two zp) yp
  have size := Nat.mul_le_mul_right (∏r∈D,r) coeff
  rw [←eq] at size
  exact ⟨_,_,_,_,ip,eq,boundedSubsetProduct covered (fun r hr=>(data hr).1.pos) (by omega)⟩

end FermatOrdinaryPool
#print axioms FermatOrdinaryPool.decomposition
