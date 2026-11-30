import FermatPrefixSourceDivisors
import FermatSmoothWindowScaling

/-! A distant divisor must already occur in the binary component itself. -/
namespace FermatDistantBinaryRoot
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior

private theorem carry (u:ℕ):101155638593000*(65+u)≤2^(64+u):=by
  induction u with
  | zero => decide
  | succ u ih =>
    have grow:101155638593000≤2^(64+u):=(by decide : 101155638593000≤2^64).trans
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
    rw [show 64+(u+1)=(64+u)+1 by omega,pow_succ]
    omega

private theorem log_loss {a:ℕ} (big:64000≤a):65537*y*a≤2^(a/1000):=by
  change 101155638593*a≤2^(a/1000)
  have hi:=carry (a/1000-64)
  rw [show 64+(a/1000-64)=a/1000 by omega] at hi
  omega

theorem seed_bound {n m:ℕ} (h:Branch n y m):
    seed n≤65537*y*n.factorization 2*(∏p∈roots n y,p):=by
  let a:=n.factorization 2
  have pos:0<a:=by dsimp only [a]; rw [h.exponent]; have :=h.odd.pos; omega
  have yp:=((h.repeats y).mp (by simp)).1
  have loss:y^(seed n).factorization y≤y*a:=by
    by_cases hit:y∣seed n
    · have eq:=FermatBinaryRadical.valuation h yp hit
      rw [eq,pow_add,pow_one]
      exact Nat.mul_le_mul_left y (Nat.le_of_dvd pos (Nat.ordProj_dvd a y))
    · rw [Nat.factorization_eq_zero_of_not_dvd hit,pow_zero]
      exact Nat.mul_pos (by decide : 0<y) pos
  rw [FermatBinaryRootLoss.decomposition h (by decide) ]
  apply Nat.mul_le_mul_right
  change 65537*y^(seed n).factorization y≤65537*y*a
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 65537 loss

private theorem raise {W b u:ℕ} (h:W+1<b) (sp:0<u):W^u+1<b^u:=
  (Nat.succ_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self W) sp.ne')).trans_lt (Nat.pow_lt_pow_left h sp.ne')

set_option maxRecDepth 16000 in
set_option exponentiation.threshold 6000 in
theorem distant {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    ∃p∈roots n u,10^(1577*4^(m.primeFactorsList.length-2))<p:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  let t:=m.primeFactorsList.length-2
  let s:=4^t
  let W:ℕ:=(10^1577)^s
  let a:=n.factorization 2
  have sp:0<s:=pow_pos (by decide) _
  have cap0:FermatSmoothParityCount.count 5239 328 255≤37854379:=by
    rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have cap:=(FermatSmoothWindowScaling.scale 5239 328 255 t).trans (Nat.mul_le_mul_left (64^t) cap0)
  have bits:W+1<2^(s*5239):=by simpa only [W,Nat.mul_comm s,pow_mul] using raise (by decide +kernel : (10:ℕ)^1577+1<2^5239) sp
  have zs:W+1<65537^(s*328):=by simpa only [W,Nat.mul_comm s,pow_mul] using raise (by decide +kernel : (10:ℕ)^1577+1<65537^328) sp
  have ys:W+1<y^(s*255):=by simpa only [W,Nat.mul_comm s,pow_mul] using raise (by decide +kernel : (10:ℕ)^1577+1<y^255) sp
  have wp:0<W:=pow_pos (by positivity : 0<(10:ℕ)^1577) _
  have frac:=FermatPrefixSourceDivisors.fraction h wp bits zs ys cap
  change ∃p∈roots n 1543489,10^(1577*s)<p
  rw [pow_mul]
  by_contra! small
  have product:=FermatPrefixSourceDivisors.binary h small frac
  have form:(s*5239)*(64^t*37854379)=198319091581*256^t:=by
    change (4^t*5239)*(64^t*37854379)=198319091581*(4*64)^t
    rw [mul_pow]; ring
  rw [form] at product
  have low:=FermatMultiplierCofactorGap.growth h bad
  change 198529729136*331^t≤a at low
  have ord:(256:ℕ)^t≤331^t:=Nat.pow_le_pow_left (by decide) _
  have nonzero:0<(256:ℕ)^t:=by positivity
  have budget:=Nat.mul_le_mul (log_loss (by omega : 64000≤a)) product
  have seed:=seed_bound h
  change 2^a+1≤65537*y*a*(∏p∈roots n y,p) at seed
  have endp:a/1000+198319091581*256^t<a:=by omega
  have high:2^(a/1000+198319091581*256^t)<2^a:=Nat.pow_lt_pow_right (by decide) endp
  rw [←pow_add] at budget
  omega
end FermatDistantBinaryRoot
#print axioms FermatDistantBinaryRoot.seed_bound
#print axioms FermatDistantBinaryRoot.distant
