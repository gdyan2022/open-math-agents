import FermatFixedPrimitiveWindows
import FermatSmoothWindowScaling

/-! The very large ordinary prime can be selected at the full signed order
of the multiplier, even when extra prime factors repeat. -/
namespace FermatPrimitiveMultiplierGrowth
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039Phase (y)
open FermatFixed8039BinaryBlocks (rank)
open EarlierPairArithmetic.FermatActualExterior

theorem totient_step (s p:ℕ) (pr:p.Prime):
    (p-1)*(2*s).totient≤(2*(p*s)).totient:=by
  rw [show 2*(p*s)=p*(2*s) by ring]
  by_cases divides:p∣2*s
  · rw [Nat.totient_mul_of_prime_of_dvd pr divides]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · rw [Nat.totient_mul (pr.coprime_iff_not_dvd.mpr divides),Nat.totient_prime pr]

private abbrev E:ℕ:=12408108071
private theorem ledger {B A C₀:ℕ} (cp₀:1≤C₀) (idx₀:2*B≤2^C₀)
    (room₀:A+C₀+1≤15999*((2*B).totient/1000))
    (xs:List ℕ) (rough:∀p∈xs,p.Prime ∧ 331≤p):
    ∃C:ℕ,1≤C ∧ 2*(B*xs.prod)≤2^C ∧ A*256^xs.length+C+1≤15999*((2*(B*xs.prod)).totient/1000):=by
  induction xs with
  | nil => simpa only [List.prod_nil,mul_one,List.length_nil,pow_zero] using
             (show ∃C:ℕ,1≤C ∧ 2*B≤2^C ∧ A+C+1≤15999*((2*B).totient/1000) from ⟨C₀,cp₀,idx₀,room₀⟩)
  | cons p xs ih =>
    obtain ⟨pr,lo⟩:=rough p (by simp)
    obtain ⟨C,cp,idx,room⟩:=ih (fun q mq=>rough q (.tail _ mq))
    let s:=B*xs.prod
    let H:=A*256^xs.length
    change 2*s≤2^C at idx
    change H+C+1≤15999*((2*s).totient/1000) at room
    have pm:p≤2^(p-1):=by
      have lt:p-1<2^(p-1):=Nat.lt_two_pow_self
      omega
    have step:=totient_step s p pr
    have share:(p-1)*((2*s).totient/1000)≤(2*(p*s)).totient/1000:=by
      apply (Nat.le_div_iff_mul_le (by decide : 0<1000)).mpr
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans step
    have dd:256*H≤(p-1)*H:=Nat.mul_le_mul_right _ (by omega)
    have cc:2*C≤(p-1)*C:=Nat.mul_le_mul_right _ (by omega)
    have rem:(p-1)*(H+C+1)≤15999*((2*(p*s)).totient/1000):=by
      calc (p-1)*(H+C+1)≤(p-1)*(15999*((2*s).totient/1000)):=Nat.mul_le_mul_left _ room
           _=15999*((p-1)*((2*s).totient/1000)):=by ring
           _≤15999*((2*(p*s)).totient/1000):=Nat.mul_le_mul_left _ share
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at rem
    refine ⟨C+(p-1),by omega,?_,?_⟩
    · simp only [List.prod_cons]
      calc 2*(B*(p*xs.prod))=(2*s)*p:=by dsimp only [s]; ring
           _≤2^C*2^(p-1):=Nat.mul_le_mul idx pm
           _=2^(C+(p-1)):=(pow_add _ _ _).symm
    · simp only [List.prod_cons,List.length_cons,pow_succ]
      rw [show B*(p*xs.prod)=p*s by dsimp only [s]; ring]
      rw [show A*(256^xs.length*256)=256*H by dsimp only [H]; ring]
      omega

private theorem raise {W b u:ℕ} (h:W+1<b) (sp:0<u):W^u+1<b^u:=
  (Nat.succ_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self W) sp.ne')).trans_lt (Nat.pow_lt_pow_left h sp.ne')

theorem scaled_by {n m B t F L J K N C₀:ℕ} (h:Branch n y m) (tp:0<t) (part:B*t∣m)
    (rough:∀p∈t.primeFactorsList,p.Prime ∧ 331≤p)
    (bp:0<B) (ok:FermatPrimitiveSourceWindow.eligible (B*t)) (cp₀:1≤C₀) (idx₀:2*B≤2^C₀)
    (room₀:L*N+C₀+1≤15999*((2*B).totient/1000))
    (grid:ℕ→ℕ→ℕ→ℕ)
    (grow:∀k:ℕ,grid (4^k*L) (4^k*J) (4^k*K)≤64^k*grid L J K)
    (budget:∀ {W I G V H:ℕ},0<W → W+1<2^I → W+1<65537^G → W+1<y^V → grid I G V≤H →
      ∃a den:ℕ,0<den ∧ den≤2^(I*H) ∧
        (∏p∈FermatWindowRankByPrefix.smallPrimes n y W,FermatAdaptiveSeparation.unit p)=FermatAdaptiveSeparation.ratio a den)
    (c₀:grid L J K≤N)
    (b₂:10^F+1<2^L) (bz:10^F+1<65537^J) (byy:10^F+1<y^K):
    ∃p∈ranked n y (B*t),10^(F*4^t.primeFactorsList.length)<p:=by
  obtain ⟨C,_,idx,room⟩:=ledger cp₀ idx₀ room₀ t.primeFactorsList rough
  rw [Nat.prod_primeFactorsList tp.ne'] at idx room
  let k:=t.primeFactorsList.length
  let s:=4^k
  let W:ℕ:=(10^F)^s
  have sp:0<s:=pow_pos (by decide) _
  have cap:=(grow k).trans (Nat.mul_le_mul_left (64^k) c₀)
  have bits:W+1<2^(s*L):=by simpa only [W,Nat.mul_comm s,pow_mul] using raise b₂ sp
  have zs:W+1<65537^(s*J):=by simpa only [W,Nat.mul_comm s,pow_mul] using raise bz sp
  have ys:W+1<y^(s*K):=by simpa only [W,Nat.mul_comm s,pow_mul] using raise byy sp
  have frac:=budget (by dsimp only [W]; positivity : 0<W) bits zs ys cap
  have form:(s*L)*(64^k*N)=(L*N)*256^k:=by
    change (4^k*L)*(64^k*N)=(L*N)*(4*64)^k
    rw [mul_pow]; ring
  rw [form] at frac
  have r:=FermatPrimitiveSourceWindow.primitive_at h part (Nat.mul_pos bp tp) ok idx (Nat.le_of_succ_le room) frac
  rw [pow_mul]
  exact r

theorem scaled_for {n m B t F L J K N C₀:ℕ} (h:Branch n y m) (tp:0<t) (part:B*t∣m)
    (rough:∀p∈t.primeFactorsList,p.Prime ∧ 331≤p)
    (bp:0<B) (ok:FermatPrimitiveSourceWindow.eligible (B*t)) (cp₀:1≤C₀) (idx₀:2*B≤2^C₀)
    (room₀:L*N+C₀+1≤15999*((2*B).totient/1000))
    (c₀:FermatSmoothParityCount.count L J K≤N)
    (b₂:10^F+1<2^L) (bz:10^F+1<65537^J) (byy:10^F+1<y^K):
    ∃p∈ranked n y (B*t),10^(F*4^t.primeFactorsList.length)<p:=
  scaled_by h tp part rough bp ok cp₀ idx₀ room₀ FermatSmoothParityCount.count
    (FermatSmoothWindowScaling.scale L J K) (fun w z v a c=>FermatPrefixSourceDivisors.fraction h w z v a c)
    c₀ b₂ bz byy

theorem scaled_at {n m B t F L J K N C₀:ℕ} (h:Branch n y m) (tp:0<t) (part:B*t∣m)
    (rough:∀p∈t.primeFactorsList,p.Prime ∧ 331≤p)
    (big:y<2*(B*t)) (cp₀:1≤C₀) (idx₀:2*B≤2^C₀)
    (room₀:L*N+C₀+1≤15999*((2*B).totient/1000))
    (c₀:FermatSmoothParityCount.count L J K≤N)
    (b₂:10^F+1<2^L) (bz:10^F+1<65537^J) (byy:10^F+1<y^K):
    ∃p∈ranked n y (B*t),10^(F*4^t.primeFactorsList.length)<p:=by
  have bp:0<B:=by by_contra! zero; rw [show B=0 by omega,zero_mul,mul_zero] at big; omega
  exact scaled_for h tp part rough bp (Or.inl big) cp₀ idx₀ room₀ c₀ b₂ bz byy

theorem scaled {n m B t F L J K N C₀:ℕ} (h:Branch n y m) (tp:0<t) (part:B*t∣m)
    (rough:∀p∈t.primeFactorsList,p.Prime ∧ 331≤p)
    (big:y<2*B) (cp₀:1≤C₀) (idx₀:2*B≤2^C₀)
    (room₀:L*N+C₀+1≤15999*((2*B).totient/1000))
    (c₀:FermatSmoothParityCount.count L J K≤N)
    (b₂:10^F+1<2^L) (bz:10^F+1<65537^J) (byy:10^F+1<y^K):
    ∃p∈ranked n y (B*t),10^(F*4^t.primeFactorsList.length)<p:=
  scaled_at h tp part rough (big.trans_le (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right B tp)))
    cp₀ idx₀ room₀ c₀ b₂ bz byy

set_option maxRecDepth 16000 in
set_option exponentiation.threshold 6000 in
theorem at_multiple {n m t:ℕ} (h:Branch n y m) (tp:0<t) (part:E*t∣m)
    (rough:∀p∈t.primeFactorsList,p.Prime ∧ 331≤p):
    ∃p∈ranked n y (E*t),10^(1577*4^t.primeFactorsList.length)<p:=by
  have pu:(8039:ℕ).Prime:=by norm_num1
  have pv:(1543489:ℕ).Prime:=by norm_num1
  have form:(2*E).totient=8038*1543488:=by
    change (2*(8039*1543489)).totient=_
    rw [Nat.totient_mul (by decide +kernel : (2:ℕ).Coprime (8039*1543489)),
      Nat.totient_mul (by decide +kernel : (8039:ℕ).Coprime 1543489),
      Nat.totient_two,Nat.totient_prime pu,Nat.totient_prime pv,one_mul]
  apply scaled (L:=5239) (J:=328) (K:=255) (N:=37854379) (C₀:=35) h tp part rough
    (by decide) (by decide) (by decide) _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [form]; decide +kernel
  · rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel

theorem divisor {n u m t s:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n))
    (shape:m=12408108071*t) (div:s∣t):∃p∈ranked n u (12408108071*s),10^(1577*4^s.primeFactorsList.length)<p:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have mp:=h.odd.pos
  have tp:0<t:=by by_contra! zero; rw [show t=0 by omega,mul_zero] at shape; omega
  have sp:0<s:=Nat.pos_of_dvd_of_pos div tp
  have part:E*s∣m:=by
    obtain ⟨r,hr⟩:=div
    exact ⟨r,by rw [shape,hr]; ac_rfl⟩
  apply at_multiple h sp part
  intro p pm
  have pr:=Nat.prime_of_mem_primeFactorsList pm
  exact ⟨pr,FermatMultiplierCofactorGap.least h bad shape pr ((Nat.dvd_of_mem_primeFactorsList pm).trans div)⟩

theorem full {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    ∃p∈ranked n u m,10^(1577*4^(m.primeFactorsList.length-2))<p:=by
  obtain ⟨t,shape,_,_,count⟩:=FermatLastBinaryPeriod.decomposition h bad
  have result:=divisor h bad shape (dvd_refl t)
  rwa [←shape,show t.primeFactorsList.length=m.primeFactorsList.length-2 by omega] at result
end FermatPrimitiveMultiplierGrowth
#print axioms FermatPrimitiveMultiplierGrowth.scaled_by
#print axioms FermatPrimitiveMultiplierGrowth.scaled_for
#print axioms FermatPrimitiveMultiplierGrowth.scaled_at
#print axioms FermatPrimitiveMultiplierGrowth.scaled
#print axioms FermatPrimitiveMultiplierGrowth.at_multiple
#print axioms FermatPrimitiveMultiplierGrowth.divisor
#print axioms FermatPrimitiveMultiplierGrowth.full
