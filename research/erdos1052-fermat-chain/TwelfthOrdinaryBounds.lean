import EleventhOrdinaryBounds
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Remove an arbitrary ordinary subset, including one new prime beyond the
ten-prime core. Each free boundary point accepts at most one ordinary path. -/
namespace ThreeChainTail
open Finset

def weight(X p : ℕ) : ℚ := 2 / (max X (p-1) : ℕ)
def cost (X p : ℕ) : ℚ := if X ≤ p-1 then 1 / ((p-1 : ℕ) : ℚ) else 0

theorem cost_le {X : ℕ} (pos : 0 < X) (p : ℕ) : cost X p ≤ weight X p := by
  unfold cost weight
  split
  · rename_i h
    rw [max_eq_right h]
    have hp : (0:ℚ) < ((p-1 : ℕ) : ℚ) := by exact_mod_cast lt_of_lt_of_le pos h
    exact div_le_div_of_nonneg_right (by norm_num) hp.le
  · positivity

private theorem edge_cost {X p q : ℕ} (pos : 0 < X) (growth : 2*(q-1) ≤ p-1) :
    weight X p ≤ weight X q - cost X q := by
  by_cases high : X ≤ q-1
  · have h := max_eq_right high
    have hp : X ≤ p-1 := by omega
    simp only [weight,cost,if_pos high,h,max_eq_right hp]
    have Q : 0 < ((q-1 : ℕ) : ℚ) := by exact_mod_cast lt_of_lt_of_le pos high
    have P : 0 < ((p-1 : ℕ) : ℚ) := by exact_mod_cast lt_of_lt_of_le pos hp
    have d : (2:ℚ)*((q-1 : ℕ):ℚ) ≤ ((p-1 : ℕ):ℚ) := by exact_mod_cast growth
    field_simp
    linarith
  · simp only [weight,cost,if_neg high,sub_zero,max_eq_left (Nat.le_of_not_ge high)]
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact_mod_cast pos
    · exact_mod_cast le_max_left X (p-1)

theorem tail {S T : Finset ℕ} {X : ℕ} (pos : 0 < X) (sub : T ⊆ S) (g : ℕ → ℕ)
    (inside : ∀ p ∈ T, g p ∈ S) (inj : Set.InjOn g (↑T))
    (growth : ∀ p ∈ T, 2*(g p-1) ≤ p-1) :
    ∑ p ∈ S, cost X p ≤ ∑ p ∈ S \ T, weight X p :=
  transport sub g inside inj (fun p _ => cost_le pos p) (fun p h => edge_cost pos (growth p h))

/-- Each dyadic shell has no more members than there are chain bottoms
below the upper endpoint of the shell. -/
theorem shell {S T : Finset ℕ} {X : ℕ} (sub : T ⊆ S) (g : ℕ → ℕ)
    (inside : ∀ p ∈ T, g p ∈ S) (inj : Set.InjOn g (↑T))
    (growth : ∀ p ∈ T, 2*(g p-1) ≤ p-1) :
    (S.filter (fun p => X ≤ p-1 ∧ p-1 < 2*X)).card ≤
      ((S \ T).filter (fun p => p-1 < 2*X)).card := by
  let w (p:ℕ) : ℚ := if p-1<2*X then 1 else 0
  let c (p:ℕ) : ℚ := if X≤p-1 ∧ p-1<2*X then 1 else 0
  have charge (p:ℕ) : c p ≤ w p := by
    simp only [c,w]
    split_ifs <;> norm_num <;> omega
  have edge (p:ℕ) (hp:p∈T) : w p ≤ w (g p) - c (g p) := by
    have h := growth p hp
    simp only [w,c]
    split_ifs <;> norm_num <;> omega
  have h := transport sub g inside inj (fun p _ => charge p) edge
  simpa only [c,w,Finset.sum_boole, Nat.cast_le] using h

#print axioms tail
#print axioms shell
end ThreeChainTail

namespace FermatTwelfthPaths
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatExterior EarlierPairArithmetic.FermatActualExterior FermatEleventhFront
open FermatEleventhPotential (tail)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_child two_mul_le)

theorem frontier_insert (Q : Finset ℕ) (v : ℕ) :
    EarlierPairArithmetic.FermatExterior.frontier (insert v Q) ⊆ insert v (EarlierPairArithmetic.FermatExterior.frontier Q) := by
  intro c mc
  obtain ⟨inside,unspent⟩ := mem_filter.mp mc
  rcases mem_insert.mp inside with e|old
  · exact mem_insert.mpr (Or.inl e)
  · exact mem_insert_of_mem (mem_filter.mpr
      ⟨old,fun r mr=>unspent r (mem_insert_of_mem mr)⟩)

theorem four_endpoints (q : ℕ) : (EarlierPairArithmetic.FermatExterior.frontier (insert q core)).card≤4 := by
  have h := card_le_card (frontier_insert core q)
  rw [core_paths.2] at h
  have sz : front.card=3 := by decide
  have := card_insert_le q front
  omega

theorem sum_paths {n B : ℕ} {S C : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀u:ℕ,u∈S ↔ u.Prime ∧ u≠2 ∧ u^2∣n)
    (sub : C⊆ordinary n S) (pos : 0<B) (cut : ∀r∈ordinary n S\C,B<r) :
    ∃M U : Finset ℕ, M⊆ordinary n S\C ∧ U⊆ordinary n S\C ∧
      (∀q∈M,∃j:ℕ,q+1=2^j) ∧
      (∀q∈U,2∣q+1 ∧ oddPart q≠1 ∧ ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈S) ∧
      ∑p∈ordinary n S\C,1/(p:ℚ) ≤ ((EarlierPairArithmetic.FermatExterior.frontier C).card:ℚ)*(2/(B:ℚ))+
        (∑q∈M,tail q)+(∑q∈U,tail q) := by
  classical
  let P := ordinary n S
  let X := P\C
  obtain ⟨cl,_,unique,_,_,_,_,_⟩ := facts (fun r (mr:r∈P)=>prime mr)
    (fun _ pr dv=>kernel (fun u mu=>((spec u).mp mu).1) pr dv) (balance hn two spec)
  obtain ⟨g,hg⟩ := exists_child S
  let I := X.filter (fun q=>g q∈X)
  let L := X\I
  let A := L.filter (fun q=>g q≠1)
  let T := L\A
  let M := T.filter (fun q=>oddPart q=1)
  let U := T\M
  have xp {q : ℕ} (mq : q∈X) : q∈P := (mem_sdiff.mp mq).1
  have ix {q : ℕ} (mq : q∈I) : q∈X := (mem_filter.mp mq).1
  have down {q : ℕ} (mq : q∈I) : g q∈X := (mem_filter.mp mq).2
  have lx {q : ℕ} (mq : q∈L) : q∈X := (mem_sdiff.mp mq).1
  have al {q : ℕ} (mq : q∈A) : q∈L := (mem_filter.mp mq).1
  have tl {q : ℕ} (mq : q∈T) : q∈L := (mem_sdiff.mp mq).1
  have mt {q : ℕ} (mq : q∈M) : q∈T := (mem_filter.mp mq).1
  have ut {q : ℕ} (mq : q∈U) : q∈T := (mem_sdiff.mp mq).1
  have inject {q v : ℕ} (mq : q∈X) (mv : v∈X) (ne : g q≠1) (eq : g q=g v) : q=v := by
    have gg := (hg q).2.2.1 ne
    exact unique _ gg.1 gg.2.1 gg.2.2 q (xp mq) v (xp mv) (hg q).1 (eq ▸ (hg v).1)
  have gne {q : ℕ} (mq : q∈I) : g q≠1 := fun e=>Nat.not_prime_one (e ▸ (prime (xp (down mq))).1)
  have injI : Set.InjOn g (↑I) := fun _ mq _ mv e => inject (ix mq) (ix mv) (gne mq) e
  have flow := ThreeChainTail.tail (X:=1) (S:=X) (T:=I) (by decide) (filter_subset _ _) g
    (fun _ mq=>down mq) injI (fun q mq=>by
      have cq := prime (xp (down mq))
      have pq := prime (xp (ix mq))
      have le := two_mul_le cq.1 cq.2 pq.1 pq.2 (hg q).1
      have := cq.1.two_le
      omega)
  have tall (q : ℕ) (mq : q∈X) : 2≤q := (prime (xp mq)).1.two_le
  have path : ∑q∈X,1/(q:ℚ) ≤ ∑q∈L,tail q := by
    apply le_trans (b:=∑q∈X,ThreeChainTail.cost 1 q) (sum_le_sum (fun q mq=>?_))
    · apply flow.trans
      apply sum_le_sum
      intro q mq
      have ge := tall q (lx mq)
      simp only [ThreeChainTail.weight,tail,max_eq_right (by omega : 1≤q-1),
        Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
      exact le_rfl
    · have ge := tall q mq
      have rr : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
      simp only [ThreeChainTail.cost,if_pos (by omega : 1≤q-1),
        Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have inFront {q : ℕ} (mq : q∈A) : g q∈EarlierPairArithmetic.FermatExterior.frontier C := by
    obtain ⟨lq,ne⟩ := mem_filter.mp mq
    have gc := (hg q).2.2.1 ne
    have inP := cl _ gc.1 gc.2.1 gc.2.2 q (xp (lx lq)) (hg q).1
    have inC : g q∈C := by
      by_contra no
      exact (mem_sdiff.mp lq).2 (mem_filter.mpr ⟨lx lq,mem_sdiff.mpr ⟨inP,no⟩⟩)
    refine mem_filter.mpr ⟨inC,?_⟩
    intro v mv dv
    have same := unique _ gc.1 gc.2.1 gc.2.2 q (xp (lx lq)) v (sub mv) (hg q).1 dv
    exact (mem_sdiff.mp (lx lq)).2 (same ▸ mv)
  have injA : Set.InjOn g (↑A) := fun _ mq _ mv e =>
    inject (lx (al mq)) (lx (al mv)) (mem_filter.mp mq).2 e
  have count : A.card≤(EarlierPairArithmetic.FermatExterior.frontier C).card := card_le_card_of_injOn g (fun q mq=>inFront mq) injA
  have bb : (0:ℚ)<B := by exact_mod_cast pos
  have take : ∑q∈A,tail q ≤ ((EarlierPairArithmetic.FermatExterior.frontier C).card:ℚ)*(2/(B:ℚ)) := by
    calc _ ≤ ∑_q∈A,(2/(B:ℚ)) := by
           refine sum_le_sum (fun q mq=>?_ )
           have le : (B:ℚ)+1≤q := by exact_mod_cast (show B+1≤q from cut q (lx (al mq)))
           exact div_le_div_of_nonneg_left (by norm_num) bb (by linarith)
         _ = (A.card:ℚ)*(2/(B:ℚ)) := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
  have s1 := sum_sdiff (f:=tail) (show A⊆L from filter_subset _ _)
  have s2 := sum_sdiff (f:=tail) (show M⊆T from filter_subset _ _)
  change (∑q∈T,tail q)+(∑q∈A,tail q)=∑q∈L,tail q at s1
  change (∑q∈U,tail q)+(∑q∈M,tail q)=∑q∈T,tail q at s2
  refine ⟨M,U,fun _ mq=>lx (tl (mt mq)),fun _ mq=>lx (tl (ut mq)),?_,?_,?_⟩
  · intro q mq
    refine ⟨(q+1).factorization 2,?_⟩
    have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^(q+1).factorization 2*oddPart q=q+1 at eq
    simpa only [(mem_filter.mp mq).2,mul_one] using eq.symm
  · intro q mq
    have qt := ut mq
    have gone : g q=1 := by
      by_contra no
      exact (mem_sdiff.mp qt).2 (mem_filter.mpr ⟨tl qt,no⟩)
    obtain ⟨pr,ne⟩ := prime (xp (lx (tl qt)))
    exact ⟨(pr.odd_of_ne_two ne).add_one.two_dvd,fun eq=>(mem_sdiff.mp mq).2
      (mem_filter.mpr ⟨qt,eq⟩),(hg q).2.1 gone⟩
  · change (∑q∈X,1/(q:ℚ)) ≤ _
    linarith only [path,s1,s2,take]

theorem four {n B v : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀u:ℕ,u∈S ↔ u.Prime ∧ u≠2 ∧ u^2∣n)
    (base : core⊆ordinary n S) (known : v∈ordinary n S) (pos : 0<B)
    (cut : ∀r∈ordinary n S\insert v core,B<r) :
    ∃M U : Finset ℕ, M⊆ordinary n S\insert v core ∧ U⊆ordinary n S\insert v core ∧
      (∀q∈M,∃j:ℕ,q+1=2^j) ∧
      (∀q∈U,2∣q+1 ∧ oddPart q≠1 ∧ ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈S) ∧
      ∑p∈ordinary n S\insert v core,1/(p:ℚ) ≤ 8/(B:ℚ)+(∑q∈M,tail q)+(∑q∈U,tail q) := by
  obtain ⟨M,U,m,u,s,t,price⟩ := sum_paths hn two spec (insert_subset known base) pos cut
  refine ⟨M,U,m,u,s,t,?_⟩
  have le : ((EarlierPairArithmetic.FermatExterior.frontier (insert v core)).card:ℚ)≤4 := by exact_mod_cast four_endpoints v
  have bd := mul_le_mul_of_nonneg_right le (show 0≤2/(B:ℚ) by positivity)
  linarith only [price,bd,show (4:ℚ)*(2/(B:ℚ))=8/(B:ℚ) by ring]

end FermatTwelfthPaths

/-! The least actual leaf in one fourfold sequence allows an arbitrary
cutoff. No enumeration of the exceptional base is needed. -/
namespace FermatTwelfthSeries
open Finset FermatEleventhSeries
open FermatEleventhPotential (tail)

theorem after_cut {B H : ℕ} {U : Finset ℕ} (bp : 0<B) (hp : 0<H)
    (cut : ∀q∈U,B<q) (rep : ∀q∈U,∃i:ℕ,q+1=H*4^i) :
    ∑q∈U,tail q ≤ 8/(3*(B:ℚ)) := by
  classical
  by_cases t : U.Nonempty
  · let r := U.min' t
    have rm : r∈U := min'_mem _ _
    obtain ⟨i,first⟩ := rep r rm
    have shifted (q : ℕ) (mq : q∈U) : ∃j:ℕ,q+1=(r+1)*4^j := by
      obtain ⟨k,current⟩ := rep q mq
      have minimum : r≤q := min'_le _ _ mq
      have ex : i≤k := by
        by_contra! low
        have lt := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1<4) low) hp
        rw [←current,←first] at lt
        omega
      refine ⟨k-i,?_⟩
      rw [first,Nat.mul_assoc,←pow_add,Nat.add_sub_of_le ex]
      exact current
    have rb := cut r rm
    have limit := geometric (w:=tail) (H:=r+1) (by omega) shifted (fun _ _=>le_rfl)
    have hq : (B:ℚ)+1≤r := by exact_mod_cast (show B+1≤r from rb)
    have pos : (0:ℚ)<B := by exact_mod_cast bp
    apply limit.trans
    unfold series
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · rw [not_nonempty_iff_eq_empty.mp t,sum_empty]
    positivity

theorem single {B y : ℕ} {U : Finset ℕ} (bp : 0<B) (yp : 0<y)
    (cut : ∀q∈U,B<q) (res : ∀q∈U,q%3=1)
    (pow : ∀q∈U,∃i:ℕ,0 < i ∧ q+1=2^i*y) :
    ∑q∈U,tail q ≤ 8/(3*(B:ℚ)) := by
  apply after_cut bp (show 0<firstHeight y by unfold firstHeight; split <;> omega) cut
  intro q mq
  obtain ⟨i,hi,eq⟩ := pow q mq
  exact from_dyadic hi (res q mq) eq

theorem mersenne {U : Finset ℕ} (data : ∀q∈U,q.Prime ∧ 524287<q ∧ q%3=1)
    (pow : ∀q∈U,∃i:ℕ,q+1=2^i) :
    ∑q∈U,tail q ≤ series (2^31) := by
  refine geometric (by decide) ?_ (fun _ _=>le_rfl)
  intro q mq
  obtain ⟨qp,lo,res⟩ := data q mq
  exact (FermatEleventhFixedLeaves.mersenne_shape qp (by omega) res (pow q mq)).resolve_left (by omega)

theorem low_z {U : Finset ℕ} (data : ∀q∈U,q.Prime ∧ 262147<q ∧ q%3=1)
    (pow : ∀q∈U,∃i:ℕ,0 < i ∧ q+1=2^i*65537) :
    ∑q∈U,tail q ≤ series (2^14*65537) := by
  refine geometric (by decide) ?_ (fun _ _=>le_rfl)
  intro q mq
  obtain ⟨qp,lo,res⟩ := data q mq
  exact (FermatEleventhFixedLeaves.low_z_shape qp res (pow q mq)).resolve_left (by omega)

theorem high_z {z : ℕ} {U : Finset ℕ} (zl : 167772161≤z) (zr : z%3=2)
    (res : ∀q∈U,q%3=1) (pow : ∀q∈U,∃i:ℕ,0 < i ∧ q+1=2^i*z) :
    ∑q∈U,tail q ≤ series (4*167772161) := by
  have rep (q : ℕ) (mq : q∈U) : ∃k:ℕ,q+1=(4*z)*4^k := by
    obtain ⟨i,ip,eq⟩ := pow q mq
    simpa [firstHeight,zr] using from_dyadic ip (res q mq) eq
  have b := geometric (w:=tail) (H:=4*z) (by omega) rep (fun _ _=>le_rfl)
  apply b.trans
  have zq : (167772161:ℚ)≤z := by exact_mod_cast zl
  unfold series
  push_cast
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

end FermatTwelfthSeries

/-! Complete exterior reciprocal bound after accounting for an eleventh
ordinary prime in the 7933 and 19423 branch. -/
namespace FermatTwelfthTail
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatExterior EarlierPairArithmetic.FermatActualExterior
open FermatEleventhPotential (tail)
open FermatEleventhSeries (series)

def fixedZ (z : ℕ) : ℚ := if z=65537 then series (2^14*65537) else series (4*167772161)

def bound (B z : ℕ) : ℚ := 8/(B:ℚ)+series (2^31)+8/(3*(B:ℚ))+fixedZ z+28/1000000000

theorem leaves {B y z : ℕ} {M U : Finset ℕ}
    (ne : y≠z) (yp : y.Prime) (zp : z.Prime) (yl : 25000≤y)
    (branch : z=65537 ∨ (167772161≤z ∧ z%3=2)) (xmin : 524287≤B)
    (pm : ∀q∈M,q.Prime ∧ B<q ∧ q%3=1) (pu : ∀q∈U,q.Prime ∧ B<q ∧ q%3=1)
    (powers : ∀q∈M,∃j:ℕ,q+1=2^j)
    (leaf : ∀q∈U,2∣q+1 ∧ oddPart q≠1 ∧ ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈({y,z}:Finset ℕ)) :
    (∑q∈M,tail q)+(∑q∈U,tail q) ≤ series (2^31)+8/(3*(B:ℚ))+fixedZ z+28/1000000000 := by
  classical
  let Y := U.filter (fun q=>oddPart q=y)
  let R := U\Y
  let Z := R.filter (fun q=>oddPart q=z)
  let C := R\Z
  have yu {q : ℕ} (mq : q∈Y) : q∈U := (mem_filter.mp mq).1
  have ru {q : ℕ} (mq : q∈R) : q∈U := (mem_sdiff.mp mq).1
  have zr {q : ℕ} (mq : q∈Z) : q∈R := (mem_filter.mp mq).1
  have cr {q : ℕ} (mq : q∈C) : q∈R := (mem_sdiff.mp mq).1
  have pow {q u : ℕ} (mq : q∈U) (eq : oddPart q=u) : ∃j:ℕ,0<j ∧ q+1=2^j*u := by
    refine ⟨(q+1).factorization 2,
      Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) (leaf q mq).1,?_⟩
    rw [←eq]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have m := FermatTwelfthSeries.mersenne (U:=M)
    (fun q mq=>⟨(pm q mq).1,xmin.trans_lt (pm q mq).2.1,(pm q mq).2.2⟩) powers
  have yy := FermatTwelfthSeries.single (U:=Y) (by omega : 0<B) yp.pos
    (fun q mq=>(pu q (yu mq)).2.1) (fun q mq=>(pu q (yu mq)).2.2)
    (fun q mq=>pow (yu mq) (mem_filter.mp mq).2)
  have zpow (q : ℕ) (mq : q∈Z) : ∃j:ℕ,0<j ∧ q+1=2^j*z :=
    pow (ru (zr mq)) (mem_filter.mp mq).2
  have zz : (∑q∈Z,tail q) ≤ fixedZ z := by
    unfold fixedZ
    split
    · next eq =>
      exact FermatTwelfthSeries.low_z (U:=Z)
        (fun q mq=>⟨(pu q (ru (zr mq))).1,by have := (pu q (ru (zr mq))).2.1; omega,
          (pu q (ru (zr mq))).2.2⟩) (fun q mq=>by simpa only [eq] using zpow q mq)
    · next bad =>
      obtain ⟨zl,modz⟩ := branch.resolve_left bad
      exact FermatTwelfthSeries.high_z zl modz (fun q mq=>(pu q (ru (zr mq))).2.2) zpow
  have zl : 25000≤z := by rcases branch with h|⟨h,_⟩ <;> omega
  have other (q : ℕ) (mq : q∈C) : oddPart q∉({y,z}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    rintro (h|h)
    · exact (mem_sdiff.mp (cr mq)).2 (mem_filter.mpr ⟨ru (cr mq),h⟩)
    · exact (mem_sdiff.mp mq).2 (mem_filter.mpr ⟨cr mq,h⟩)
  have cc := FermatEleventhMixed.mixed28 ne yp zp yl zl C
    (fun q mq=>by have := (pu q (ru (cr mq))).2.1; omega)
    (fun q mq=>leaf q (ru (cr mq))) other (w:=tail) (fun _ _=>le_rfl)
  have sy := sum_sdiff (f:=tail) (show Y⊆U from filter_subset _ _)
  have sz := sum_sdiff (f:=tail) (show Z⊆R from filter_subset _ _)
  change (∑q∈R,tail q)+(∑q∈Y,tail q)=∑q∈U,tail q at sy
  change (∑q∈C,tail q)+(∑q∈Z,tail q)=∑q∈R,tail q at sz
  calc _ = ((∑q∈M,tail q)+(∑q∈Y,tail q)+(∑q∈Z,tail q))+(∑q∈C,tail q) := by
           rw [←sy,←sz]
           ring
       _ ≤ _ := add_le_add (add_le_add (add_le_add m yy) zz) cc

theorem upper {n B v y z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀u:ℕ,u∈S ↔ u.Prime ∧ u≠2 ∧ u^2∣n)
    (pair : S={y,z}) (ne : y≠z) (yl : 25000≤y)
    (branch : z=65537 ∨ (167772161≤z ∧ z%3=2))
    (base : core⊆ordinary n S) (known : v∈ordinary n S) (xmin : 524287≤B)
    (cut : ∀r∈ordinary n S\insert v core,B<r)
    (res : ∀r∈ordinary n S\insert v core,r%3=1) :
    ∑p∈ordinary n S\insert v core,1/(p:ℚ) ≤ bound B z := by
  obtain ⟨M,U,ms,us,pow,leaf,paths⟩ := FermatTwelfthPaths.four hn two spec base known (by omega : 0<B) cut
  have yp := ((spec y).mp (by simp [pair])).1
  have zp := ((spec z).mp (by simp [pair])).1
  have data (r : ℕ) (mr : r∈ordinary n S\insert v core) : r.Prime ∧ B<r ∧ r%3=1 :=
    ⟨(prime (mem_sdiff.mp mr).1).1,cut r mr,res r mr⟩
  have bounds := leaves ne yp zp yl branch xmin
    (fun q mq=>data q (ms mq)) (fun q mq=>data q (us mq)) pow (by simpa only [pair] using leaf)
  unfold bound
  linarith only [paths,bounds]

theorem low_numeric : bound 2500000 65537 ≤ 4400/1000000000 := by decide +kernel
theorem high_numeric {z : ℕ} (large : 167772161≤z) :
    bound 40000000 z ≤ 301/1000000000 := by
  have ne : z≠65537 := by omega
  unfold bound fixedZ
  rw [if_neg ne]
  decide +kernel

end FermatTwelfthTail

/-! The remaining abundance after the first ordinary prime outside the core. -/
namespace FermatTwelfthAbundance
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem first_floor {y z q:ℕ} (yp:y.Prime) (qp:q.Prime) (yl:25000≤y)
    (low:z=65537 → 40423≤y)
    (row:q=63463 ∨ q=131071 ∨ q=155383 ∨ q=2*y-1 ∨ q=4*y-1) :
    (if z=65537 then 63463 else 50221)≤q := by
  have diff : 50221≤2*y-1 ∨ ¬(2*y-1).Prime := by
    by_cases enough:25111≤y
    · exact Or.inl (by omega)
    · right
      let i:Fin 111:=⟨y-25000,by omega⟩
      have t : ∀i:Fin 111,∃d∈({2,3,5,7,11,13,29,131}:Finset ℕ),1<d ∧ d<25000 ∧
          (d∣25000+i.val ∨ d∣2*(25000+i.val)-1) := by decide +kernel
      have eq:25000+i.val=y:=by dsimp [i]; omega
      obtain ⟨d,_,done,dl,div⟩:=t i
      rw [eq] at div
      intro possible
      rcases div with dy|dq
      · rcases (Nat.dvd_prime yp).mp dy with u|u <;> omega
      · rcases (Nat.dvd_prime possible).mp dq with u|u <;> omega
  by_cases eq:z=65537
  · have:=low eq; simp only [eq,if_true]; omega
  · simp only [eq,if_false]
    rcases row with h|h|h|h|h <;> try omega
    rw [h]
    exact diff.resolve_right (not_not_intro (h ▸ qp))

private theorem comp {p e l:ℕ} (pr:p.Prime) (lo:2≤l) (le:l≤p) (two:2≤e) :
    1+1/(p:ℚ)^e ≤ 1+1/(l:ℚ)^2 := by
  have pp:=pr.pos
  have big:(l:ℕ)^2≤p^e:=(Nat.pow_le_pow_left le 2).trans (Nat.pow_le_pow_right pp two)
  have lq:(0:ℚ)<l:=by exact_mod_cast (show 0<l by omega)
  exact add_le_add_right (one_div_le_one_div_of_le (pow_pos lq 2) (by exact_mod_cast big)) 1

def front (l k c:ℕ) : ℚ :=
  (1+1/(2:ℚ)^48)*((1+1/(l:ℚ)^2)*(1+1/(k:ℚ)^2))*
  ((1+1/(c:ℚ))*(68719476736/34360432957))

theorem gap {n y z q l k c:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne:y≠z) (a48:48≤n.factorization 2) (known:core⊆ordinary n {y,z})
    (qm:q∈ordinary n {y,z}) (out:q∉core) (lp:2≤l) (kp:2≤k) (cp:2≤c)
    (yl:l≤y) (zl:k≤z) (ql:c≤q) (b:ℚ) (bsmall:b<1) (numerical:front l k c < 2*(1-b)) :
    b < ∑p∈ordinary n {y,z}\(insert q core),1/(p:ℚ) := by
  by_contra! bad
  let S:Finset ℕ:={y,z}
  let P:=ordinary n S
  let C:=insert q core
  let X:=P\C
  let f:=fun p:ℕ=>1/(p:ℚ)
  obtain ⟨yp,_,yd⟩:=(spec y).mp (by simp)
  obtain ⟨zp,_,zd⟩:=(spec z).mp (by simp)
  have qp:=(prime qm).1
  have ey:=(yp.pow_dvd_iff_le_factorization hn.2.ne').mp yd
  have ez:=(zp.pow_dvd_iff_le_factorization hn.2.ne').mp zd
  have yq:(0:ℚ)<y:=by exact_mod_cast yp.pos
  have zq:(0:ℚ)<z:=by exact_mod_cast zp.pos
  have rep : (shifted n S:ℚ)/(powers n S:ℚ)=
      (1+1/(y:ℚ)^n.factorization y)*(1+1/(z:ℚ)^n.factorization z) := by
    simp only [S,shifted,powers,prod_pair ne,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    field_simp [yq.ne',zq.ne']; ring
  have maxRep:(shifted n S:ℚ)/(powers n S:ℚ)≤(1+1/(l:ℚ)^2)*(1+1/(k:ℚ)^2):=by
    rw [rep]
    exact mul_le_mul (comp yp lp yl ey) (comp zp kp zl ez) (by positivity) (by positivity)
  have aBound:1+1/(2:ℚ)^n.factorization 2≤1+1/(2:ℚ)^48:=by gcongr <;> norm_num
  have qBound:1+f q≤1+1/(c:ℚ):=by
    have cpos:(0:ℚ)<c:=by exact_mod_cast (show 0<c by omega)
    exact add_le_add_right (one_div_le_one_div_of_le cpos (by exact_mod_cast ql)) 1
  have core_prod:(∏p∈core,(1+f p))=(68719476736/34360432957:ℚ):=by decide +kernel
  have cpEq:(∏p∈C,(1+f p))=(1+f q)*(68719476736/34360432957:ℚ):=by
    rw [show C=insert q core from rfl,prod_insert out,core_prod]
  have sub:C⊆P:=insert_subset qm known
  have full:=prod_sdiff (f:=fun p=>1+f p) sub
  change (∏p∈X,(1+f p))*(∏p∈C,(1+f p))=∏p∈P,(1+f p) at full
  have xp:0≤∏p∈X,(1+f p):=prod_nonneg (fun p _=>by dsimp [f]; positivity)
  have xb:=FermatEleventhAbundance.tail_product f X (fun p=>by dsimp [f]; positivity)
  have tail:(∏p∈X,(1+f p))≤1/(1-b):=by
    apply (le_div_iff₀ (sub_pos.mpr bsmall)).mpr
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left bad 1) xp).trans xb
  have ratio:=FermatEleventhAbundance.ratio_formula hn two spec
  change (1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*(∏p∈P,(1+f p))=2 at ratio
  rw [←full,cpEq] at ratio
  have lhs:(1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*
      ((∏p∈X,(1+f p))*((1+f q)*(68719476736/34360432957:ℚ)))≤
      (1+1/(2:ℚ)^48)*((1+1/(l:ℚ)^2)*(1+1/(k:ℚ)^2))*
      ((1/(1-b))*((1+1/(c:ℚ))*(68719476736/34360432957:ℚ))) := by
    gcongr <;> first | exact tail | exact maxRep | exact aBound | exact qBound | positivity
  rw [ratio] at lhs
  have bound:2≤front l k c/(1-b):=by
    apply lhs.trans
    unfold front
    ring_nf
    exact le_rfl
  exact (not_lt_of_ge ((le_div_iff₀ (sub_pos.mpr bsmall)).mp bound)) numerical

theorem low_numeric : front 40423 65537 63463 < 2*(1-(4400/1000000000:ℚ)) := by decide +kernel
theorem high_numeric : front 25000 167772161 50221 < 2*(1-(301/1000000000:ℚ)) := by decide +kernel
end FermatTwelfthAbundance

/-! The first two ordinary primes outside the ten-prime core, with finite
upper bounds for the second of them. -/
namespace FermatTwelfthActual
open Finset EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
def limit (z:ℕ):ℕ:=if z=65537 then 2500000 else 40000000

theorem least_two {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne:y≠z) (yl:25000≤y)
    (branch:(z=65537 ∧ 40423≤y) ∨ (167772161≤z ∧ z%3=2))
    (a48:48≤n.factorization 2) (known:core⊆ordinary n {y,z})
    (small:∀p∈ordinary n {y,z},p<49468 → p∈core) :
    ∃q∈ordinary n {y,z}\core,∃r∈ordinary n {y,z}\insert q core,
      q<r ∧ q<FermatEleventhActual.cutoff z ∧ r≤limit z ∧
      (∀ s ∈ ordinary n {y,z} \ core, q ≤ s) ∧
      (∀ s ∈ ordinary n {y,z} \ insert q core, r ≤ s) ∧
      (q=63463 ∨ q=131071 ∨ q=155383 ∨ q=2*y-1 ∨ q=4*y-1) := by
  let P:=ordinary n {y,z}
  obtain ⟨q,qm,cap,least,row⟩:=FermatEleventhActual.least_values hn two spec ne yl
    (branch.imp id And.left) a48 known small
  obtain ⟨qp,qo⟩:=mem_sdiff.mp qm
  let Y:=P\insert q core
  have zl:z=65537 → 40423≤y:=by rcases branch with h|h <;> omega
  have floor:=FermatTwelfthAbundance.first_floor ((spec y).mp (by simp)).1 (prime qp).1 yl zl row
  have res (r:ℕ) (mr:r∈Y): r%3=1 := by
    obtain ⟨rp,ro⟩:=mem_sdiff.mp mr
    exact FermatEleventhBoundary.residue hn two spec known r (mem_sdiff.mpr ⟨rp,fun cm=>ro (mem_insert_of_mem cm)⟩)
  have hit:∃r∈Y,r≤limit z:=by
    by_contra! absent
    have xmin:524287≤limit z:=by unfold limit; split <;> decide
    have bound:=FermatTwelfthTail.upper hn two spec rfl ne yl (branch.imp And.left id) known qp xmin absent res
    rcases branch with ⟨eq,big⟩|⟨big,_⟩
    · subst z
      simp only [if_true] at floor
      have necessary:=FermatTwelfthAbundance.gap hn two spec ne a48 known qp qo
        (by decide : 2≤40423) (by decide : 2≤65537) (by decide : 2≤63463)
        big le_rfl floor (4400/1000000000:ℚ) (by norm_num) FermatTwelfthAbundance.low_numeric
      exact (not_lt_of_ge (bound.trans FermatTwelfthTail.low_numeric)) necessary
    · have diff:z≠65537:=by omega
      simp only [diff,if_false] at floor
      have necessary:=FermatTwelfthAbundance.gap hn two spec ne a48 known qp qo
        (by decide : 2≤25000) (by decide : 2≤167772161) (by decide : 2≤50221)
        yl big floor (301/1000000000:ℚ) (by norm_num) FermatTwelfthAbundance.high_numeric
      rw [show limit z=40000000 by simp [limit,diff]] at bound
      exact (not_lt_of_ge (bound.trans (FermatTwelfthTail.high_numeric big))) necessary
  obtain ⟨u,um,uc⟩:=hit
  have inhabited:Y.Nonempty:=⟨u,um⟩
  let r:=Y.min' inhabited
  have mr:r∈Y:=min'_mem _ _
  have minR (s:ℕ) (ms:s∈Y) : r ≤ s := min'_le _ _ ms
  have m:=mem_sdiff.mp mr
  have neq:r≠q:=fun eq=>m.2 (eq ▸ mem_insert_self q core)
  have qle:=least r (mem_sdiff.mpr ⟨m.1,fun cm=>m.2 (mem_insert_of_mem cm)⟩)
  exact ⟨q,qm,r,mr,by omega,cap,(minR u um).trans uc,least,minR,row⟩

end FermatTwelfthActual

/-! The familiar gap below 49468 follows just from the ten simple core
primes. We use the unit-component formula in the merged #39881. -/
namespace FermatCoreGap
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052 (unitComponentBalance)
theorem gap {n:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (known:core⊆ordinary n S) :
    ∀p∈ordinary n S,p<49468 → p∈core := by
  let F:=fun r:ℕ=>1+1/(r:ℚ)^n.factorization r
  have hF (r:ℕ) (mr:r∈ordinary n S) : F r=1+1/(r:ℚ) := by
    obtain ⟨pr,nt⟩:=prime mr
    have pos:=pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mr).1))
    have no : ¬2≤n.factorization r:=fun le=>(mem_filter.mp mr).2 ((spec r).mpr
      ⟨pr,nt,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr le⟩)
    simp only [F,show n.factorization r=1 by omega,pow_one]
  have fixed : (∏r∈core,F r)=(68719476736/34360432957:ℚ):=by
    calc _ = ∏r∈core,(1+1/(r:ℚ)) := prod_congr rfl (fun r mr=>hF r (known mr))
         _ = _ := by decide +kernel
  intro p mp small
  by_contra absent
  have sub:insert p core⊆n.primeFactors:=fun r mr=>mem_of_mem_erase
    (mem_filter.mp ((insert_subset mp known) mr)).1
  have bound:=Finset.prod_le_prod_of_subset_of_one_le (f:=F) sub
    (fun r _=>by dsimp [F]; positivity)
    (fun r _ _=>by
      dsimp [F]
      have h : (0:ℚ)≤1/(r:ℚ)^n.factorization r := by positivity
      linarith only [h])
  change (∏r∈insert p core,F r)≤∏r∈n.primeFactors,F r at bound
  rw [prod_insert absent,hF p mp,fixed,show (∏r∈n.primeFactors,F r)=2 from unitComponentBalance hn] at bound
  have pp:(0:ℚ)<p:=by exact_mod_cast (prime mp).1.pos
  have inv:1/(49467:ℚ)≤1/(p:ℚ):=one_div_le_one_div_of_le pp (by exact_mod_cast (show p≤49467 by omega))
  linarith only [inv,bound]
end FermatCoreGap

namespace FermatTwelfthActual
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior

theorem two_outside_core {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne:y≠z) (yl:25000≤y)
    (branch:(z=65537 ∧ 40423≤y) ∨ (167772161≤z ∧ z%3=2))
    (a48:48≤n.factorization 2) (known:core⊆ordinary n {y,z})
    :
    ∃q∈ordinary n {y,z}\core,∃r∈ordinary n {y,z}\insert q core,
      q<r ∧ q<FermatEleventhActual.cutoff z ∧ r≤limit z ∧
      (∀ s ∈ ordinary n {y,z} \ core, q ≤ s) ∧
      (∀ s ∈ ordinary n {y,z} \ insert q core, r ≤ s) ∧
      (q=63463 ∨ q=131071 ∨ q=155383 ∨ q=2*y-1 ∨ q=4*y-1) :=
  FermatTwelfthActual.least_two hn two spec ne yl branch a48 known (FermatCoreGap.gap hn spec known)

end FermatTwelfthActual
