import FermatWeightedDyadicCharge
import FermatDyadicPredecessorForest

/-! Refine the dyadic-leaf estimate in the merged reduction #44980. Its
sourceCharge controls leaves outside the twelve dyadic shifts. The refined
forest charge at scale s is (1+2/t(s))/(s*y), at most once. The constant
for the other leaves can be supplied independently. -/
namespace FermatDyadicPredecessor
open Finset
open FermatWeightedDyadic (scales)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.Partner (sourceCharge)

def level (y:ℕ) (S:Finset ℕ) (t:ℕ→ℕ) (p:ℕ) : ℕ :=
  if y∣p+1 ∧ (p+1)/y∈S then t ((p+1)/y) else 2

def Far (y:ℕ) (A:Finset ℕ) (c0:ℚ) : Prop := ∀ T:Finset ℕ,
  (∀p∈T,p%3=1) → (∀p∈T,p%2=1) → (∀p∈T,y∣p+1) →
  (∀p∈T,∀r:ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A)) →
  (∀p∈T,∀s∈scales,p+1≠s*y) → (∑p∈T,2/((p:ℚ)+1))≤c0*(1/(y:ℚ))

def FarFamily (y:ℕ) (names:Finset ℕ) (c0:ℚ) : Prop := ∀A:Finset ℕ,
  A⊆names → (∀r∈A,r.Prime) → (∀r∈A,7933≤r) → A.card≤55 → Far y A c0

theorem defaultFar {y:ℕ} (yp:y.Prime) (y2:y≠2) (names:Finset ℕ) :
    FarFamily y names (1049/38400) := by
  intro A _ ap ab sz T res odd hit allowed missing
  exact (sourceCharge T A yp y2 ap ab sz res odd hit allowed).2.2 missing

def coefficient (S:Finset ℕ) (t:ℕ→ℕ) (c0:ℚ) : ℚ := c0 + ∑s∈S,(1+2/(t s:ℚ))/(s:ℚ)

theorem two_le_level {y:ℕ} {S:Finset ℕ} {t:ℕ→ℕ} (twos:∀s∈S,2≤t s) (p:ℕ) : 2≤level y S t p:=by
  unfold level
  split
  · rename_i w; exact twos _ w.2
  · exact le_rfl

theorem rate_le {t:ℕ→ℕ} {p:ℕ} (two:2≤t p) : rate t p≤2/((p:ℚ)+1):=by
  have tt:(2:ℚ)≤t p:=by exact_mod_cast two
  apply div_le_div_of_nonneg_right _ (by positivity)
  have dv:2/(t p:ℚ)≤1:=(div_le_one (by linarith)).mpr tt
  linarith

theorem multiplier {y c p:ℕ} {S:Finset ℕ} {t:ℕ→ℕ} (cp:c.Prime) (c2:c≠2)
    (pp:p.Prime) (p2:p≠2) (cr:c%3=1) (pr:p%3=1) (edge:c∣p+1)
    (cert:∀s∈S,∀k:ℕ,k%6=2 → k<t s → ¬(k*(s*y-1)-1).Prime) :
    level y S t c*c≤p+1 := by
  obtain ⟨k,eq⟩:=edge
  have v2:=congrArg (fun u:ℕ=>u%2) eq
  have v3:=congrArg (fun u:ℕ=>u%3) eq
  change (p+1)%2=(c*k)%2 at v2
  change (p+1)%3=(c*k)%3 at v3
  rw [Nat.add_mod,Nat.mul_mod,Nat.odd_iff.mp (cp.odd_of_ne_two c2),Nat.odd_iff.mp (pp.odd_of_ne_two p2)] at v2
  rw [Nat.add_mod,Nat.mul_mod,cr,pr] at v3
  have km:k%6=2:=by omega
  have k2:2≤k:=by omega
  apply le_trans _ (le_of_eq ((mul_comm k c).trans eq.symm))
  apply Nat.mul_le_mul_right
  unfold level
  split
  · rename_i good
    let s:=(c+1)/y
    have ck:s*y=c+1:=Nat.div_mul_cancel good.1
    by_contra! small
    apply cert s good.2 k km small
    have hval:k*(s*y-1)-1=p:=by rw [ck,Nat.add_sub_cancel,mul_comm,←eq,Nat.add_sub_cancel]
    simpa only [hval] using pp
  · exact k2

theorem charge_from_members (T A S:Finset ℕ) (t:ℕ→ℕ) {y:ℕ} (yp:y.Prime) {c0:ℚ} (far:Far y A c0)
    (res:∀p∈T,p%3=1) (odd:∀p∈T,p%2=1) (hit:∀p∈T,y∣p+1)
    (allowed:∀p∈T,∀r:ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    (twos:∀s∈S,2≤t s) (cover:∀p∈T,∀s∈scales,p+1=s*y → s∈S) :
    (∑p∈T,rate (level y S t) p) ≤ coefficient S t c0*(1/(y:ℚ)) := by
  classical
  let ix (p:ℕ):=(p+1)/y
  let N:=T.filter (fun p=>ix p∈scales)
  let L:=T\N
  have ns:N⊆T:=filter_subset _ _
  have ls:L⊆T:=sdiff_subset
  have eq (p:ℕ) (hp:p∈T) : ix p*y=p+1:=Nat.div_mul_cancel (hit p hp)
  have inj : Set.InjOn ix N:=by
    intro p hp q hq same
    have e:=congrArg (fun k=>k*y) same
    simpa only [eq p (ns hp),eq q (ns hq),Nat.add_right_cancel_iff] using e
  have inc:N.image ix ⊆ S:=by
    intro s hs
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hs
    exact cover p (ns hp) _ (mem_filter.mp hp).2 (eq p (ns hp)).symm
  have left: (∑p∈L,2/((p:ℚ)+1))≤c0*(1/(y:ℚ)):=by
    apply far L (fun p hp=>res p (ls hp)) (fun p hp=>odd p (ls hp))
      (fun p hp=>hit p (ls hp)) (fun p hp=>allowed p (ls hp))
    intro p hp s hs e
    have v : ix p=s:=by
      dsimp only [ix]
      rw [e,Nat.mul_div_cancel _ yp.pos]
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨ls hp,v ▸ hs⟩)
  have term (p:ℕ) (hp:p∈N) : rate (level y S t) p=((1+2/(t (ix p):ℚ))/(ix p:ℚ))*(1/(y:ℚ)):=by
    have e:(ix p:ℚ)*y=(p:ℚ)+1:=by exact_mod_cast eq p (ns hp)
    have sm:=inc (mem_image_of_mem ix hp)
    have lt:level y S t p=t (ix p):=if_pos ⟨hit p (ns hp),sm⟩
    rw [rate,lt,←e]
    ring
  have top:(∑s∈N.image ix,(1+2/(t s:ℚ))/(s:ℚ))≤∑s∈S,(1+2/(t s:ℚ))/(s:ℚ):=
    sum_le_sum_of_subset_of_nonneg inc (fun _ _ _=>by positivity)
  have near:(∑p∈N,rate (level y S t) p)≤(∑s∈S,(1+2/(t s:ℚ))/(s:ℚ))*(1/(y:ℚ)):=by
    calc _ = ∑p∈N,((1+2/(t (ix p):ℚ))/(ix p:ℚ))*(1/(y:ℚ)) := sum_congr rfl term
         _ = (∑s∈N.image ix,(1+2/(t s:ℚ))/(s:ℚ))*(1/(y:ℚ)) := by rw [sum_image inj,sum_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right top (by positivity)
  have rest:(∑p∈L,rate (level y S t) p)≤∑p∈L,2/((p:ℚ)+1):=sum_le_sum (fun p _=>rate_le (two_le_level twos p))
  have split: (∑p∈L,rate (level y S t) p)+(∑p∈N,rate (level y S t) p)=∑p∈T,rate (level y S t) p:=sum_sdiff ns
  rw [←split,coefficient,add_mul]
  exact add_le_add (rest.trans left) near

theorem charge (T A S:Finset ℕ) (t:ℕ→ℕ) {y:ℕ} (yp:y.Prime) {c0:ℚ} (far:Far y A c0)
    (prime:∀p∈T,p.Prime) (res:∀p∈T,p%3=1) (odd:∀p∈T,p%2=1) (hit:∀p∈T,y∣p+1)
    (allowed:∀p∈T,∀r:ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    (twos:∀s∈S,2≤t s) (cover:∀s∈scales,(s*y-1).Prime → s∈S) :
    (∑p∈T,rate (level y S t) p) ≤ coefficient S t c0*(1/(y:ℚ)) := by
  apply charge_from_members T A S t yp far res odd hit allowed twos
  intro p hp s hs e
  exact cover s hs (by simpa only [←e,Nat.add_sub_cancel] using prime p hp)

end FermatDyadicPredecessor
#print axioms FermatDyadicPredecessor.multiplier
#print axioms FermatDyadicPredecessor.charge
