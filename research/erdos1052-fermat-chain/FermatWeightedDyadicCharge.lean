import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Refine the dyadic-leaf estimate in the merged reduction #44980. Its
sourceCharge controls all leaves outside the twelve listed dyadic shifts.
A prime at scale s contributes precisely (2/s)/y, at most once. -/
namespace FermatWeightedDyadic
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.Partner (sourceCharge)

def scales : List ℕ := [1,2,4,8,16,32,64,128,256,512,1024,2048]
def coefficient (S:Finset ℕ) : ℚ := 1049/38400 + ∑s∈S,2/(s:ℚ)

theorem charge (T A S:Finset ℕ) {y:ℕ} (yp:y.Prime) (y2:y≠2)
    (apr:∀r∈A,r.Prime) (big:∀r∈A,7933≤r) (card:A.card≤55)
    (prime:∀p∈T,p.Prime) (res:∀p∈T,p%3=1) (odd:∀p∈T,p%2=1) (hit:∀p∈T,y∣p+1)
    (allowed:∀p∈T,∀r:ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    (cover:∀s∈scales,(s*y-1).Prime → s∈S) :
    (∑p∈T,2/((p:ℚ)+1)) ≤ coefficient S*(1/(y:ℚ)) := by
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
    apply cover _ (mem_filter.mp hp).2
    simpa only [eq p (ns hp),Nat.add_sub_cancel] using prime p (ns hp)
  have left: (∑p∈L,2/((p:ℚ)+1))≤(1049/38400)*(1/(y:ℚ)):=by
    apply (sourceCharge L A yp y2 apr big card (fun p hp=>res p (ls hp)) (fun p hp=>odd p (ls hp))
      (fun p hp=>hit p (ls hp)) (fun p hp=>allowed p (ls hp))).2.2
    intro p hp s hs e
    have v : ix p=s:=by
      dsimp only [ix]
      rw [e,Nat.mul_div_cancel _ yp.pos]
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨ls hp,v ▸ hs⟩)
  have term (p:ℕ) (hp:p∈N) : 2/((p:ℚ)+1)=(2/(ix p:ℚ))*(1/(y:ℚ)):=by
    have e:(ix p:ℚ)*y=(p:ℚ)+1:=by exact_mod_cast eq p (ns hp)
    rw [←e]
    ring
  have top:(∑s∈N.image ix,2/(s:ℚ))≤∑s∈S,2/(s:ℚ):=
    sum_le_sum_of_subset_of_nonneg inc (fun _ _ _=>by positivity)
  have near:(∑p∈N,2/((p:ℚ)+1))≤(∑s∈S,2/(s:ℚ))*(1/(y:ℚ)):=by
    calc _ = ∑p∈N,(2/(ix p:ℚ))*(1/(y:ℚ)) := sum_congr rfl term
         _ = (∑s∈N.image ix,2/(s:ℚ))*(1/(y:ℚ)) := by rw [sum_image inj,sum_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right top (by positivity)
  have split: (∑p∈L,2/((p:ℚ)+1))+(∑p∈N,2/((p:ℚ)+1))=∑p∈T,2/((p:ℚ)+1):=sum_sdiff ns
  rw [←split,coefficient,add_mul]
  exact add_le_add left near

end FermatWeightedDyadic
#print axioms FermatWeightedDyadic.charge
