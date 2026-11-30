import FermatDistantDyadicMass
import FermatMultiplierCofactorGap

/-! Quadrupling the bit cutoff multiplies the number of candidate triples
by at most 64, so the entire prefix dyadic budget increases at most 256-fold. -/
namespace FermatSmoothWindowScaling
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatWindowRankByPrefix
open FermatFixed8039Phase (y)

private def weight (L j k:ℕ):ℕ:=(L-16*j-20*k+1)/2
private theorem blocks (n:ℕ) (f g:ℕ→ℕ) (cell:∀j r:ℕ,r<4 → f (4*j+r)≤g j):
    (∑j∈range (4*n),f j)≤4*∑j∈range n,g j:=by
  induction n with
  | zero => simp
  | succ n ih =>
    have b0:=cell n 0 (by decide)
    have b1:=cell n 1 (by decide)
    have b2:=cell n 2 (by decide)
    have b3:=cell n 3 (by decide)
    simp only [Nat.add_zero] at b0
    rw [Nat.mul_succ]
    simp only [sum_range_succ]
    omega

theorem quadruple (L J K:ℕ):
    FermatSmoothParityCount.count (4*L) (4*J) (4*K)≤64*FermatSmoothParityCount.count L J K:=by
  have member (j r k s:ℕ) (hr:r<4) (hs:s<4):
      weight (4*L) (4*j+r) (4*k+s)≤4*weight L j k:=by unfold weight; omega
  have row (j r:ℕ) (hr:r<4):(∑k∈range (4*K),weight (4*L) (4*j+r) k)≤16*∑k∈range K,weight L j k:=by
    have x:=blocks K (weight (4*L) (4*j+r)) (fun k=>4*weight L j k) (member j r · · hr)
    rw [←mul_sum] at x
    omega
  have x:=blocks J (fun j=>∑k∈range (4*K),weight (4*L) j k) (fun j=>16*∑k∈range K,weight L j k) row
  rw [←mul_sum] at x
  change 1+(∑j∈range (4*J),∑k∈range (4*K),weight (4*L) j k)≤64*(1+∑j∈range J,∑k∈range K,weight L j k)
  omega

theorem scale (L J K t:ℕ):FermatSmoothParityCount.count ((4^t)*L) ((4^t)*J) ((4^t)*K)≤
    64^t*FermatSmoothParityCount.count L J K:=by
  induction t with
  | zero => simp
  | succ t ih =>
    have q:=quadruple ((4^t)*L) ((4^t)*J) ((4^t)*K)
    simp only [pow_succ' 4, pow_succ' 64,Nat.mul_assoc]
    exact q.trans (Nat.mul_le_mul_left 64 ih)

private theorem raised {W b u:ℕ} (h:W+1<b) (hu:0<u): W^u+1<b^u:=by
  have q:=Nat.pow_lt_pow_left (Nat.lt_succ_self W) hu.ne'
  exact (Nat.succ_le_of_lt q).trans_lt (Nat.pow_lt_pow_left h hu.ne')

set_option maxRecDepth 16000 in
set_option exponentiation.threshold 6000 in
theorem farthest {n v m:ℕ} (h:Branch n v m) (bad:¬Squarefree (seed n)):
    ∃p∈outside n v,10^(1577*4^(m.primeFactorsList.length-2))<p:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  let t:=m.primeFactorsList.length-2
  let s:=4^t
  let W:ℕ:=(10^1577)^s
  have sp:0<s:=pow_pos (by decide) _
  have cap0:FermatSmoothParityCount.count 5239 328 255≤37854379:=by
    rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have cap:=(scale 5239 328 255 t).trans (Nat.mul_le_mul_left (64^t) cap0)
  have bit0:(10:ℕ)^1577+1<2^5239:=by decide +kernel
  have z0:(10:ℕ)^1577+1<65537^328:=by decide +kernel
  have y0:(10:ℕ)^1577+1<y^255:=by decide +kernel
  have bits:W+1<2^(s*5239):=by simpa only [W,Nat.mul_comm s, pow_mul] using raised bit0 sp
  have zs:W+1<65537^(s*328):=by simpa only [W,Nat.mul_comm s,pow_mul] using raised z0 sp
  have ys:W+1<y^(s*255):=by simpa only [W,Nat.mul_comm s,pow_mul] using raised y0 sp
  have wide:19423≤W:= (by decide +kernel : 19423≤10^1577).trans (Nat.le_self_pow sp.ne' _)
  have mass:=FermatDistantDyadicMass.smooth h wide bits zs ys cap
  have low:=FermatMultiplierCofactorGap.growth h bad
  change 198529729136*331^t≤n.factorization 2 at low
  have form:(s*5239)*(64^t*37854379)=198319091581*256^t:=by
    change (4^t*5239)*(64^t*37854379)=198319091581*(4*64)^t
    rw [mul_pow]; ring
  rw [form] at mass
  change ∃p∈outside n 1543489,10^(1577*s)<p
  rw [pow_mul]
  by_contra! bound
  have empty:far n y W=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨mp,gt⟩:=mem_filter.mp hp
    exact (not_le_of_gt gt) (bound p mp)
  rw [empty,sum_empty] at mass
  have ord:(256:ℕ)^t≤331^t:=Nat.pow_le_pow_left (by decide : 256≤331) t
  have positive:0<(256:ℕ)^t:=by positivity
  omega
end FermatSmoothWindowScaling
#print axioms FermatSmoothWindowScaling.quadruple
#print axioms FermatSmoothWindowScaling.scale
#print axioms FermatSmoothWindowScaling.farthest
