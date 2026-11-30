import BinaryRank56Clash01
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets25
import BinaryRank56Tree001
import BinaryRank56Tree045

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n22 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set15 set1025) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact n23 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n24 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n572 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set72 set497) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n574 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set83 set643) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n577 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set130 set632) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n579 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set146 set622) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n581 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set168 set625) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n584 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set232 set621) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n586 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set246 set513) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n588 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set268 set411) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n590 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set307 set509) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n591 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set185 set510) : False := by
  exact c.close set185 set510 h 1567295250757 32 3920360882905316905879724182010140378235517822324743154330095818671235530752 1960180441455176376718225410108142547348107366893291326610384545500158582991 [24911704899716,47950884141929] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n589 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set185 set511) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 325865498407∈X
  · exact n590 c (admitChoice h (req 325865498407 hp) (kill325865498407 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n591 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
