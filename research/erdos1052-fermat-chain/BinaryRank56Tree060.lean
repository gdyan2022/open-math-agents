import BinaryRank56Clash01
import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Sets22
import BinaryRank56Sets25
import BinaryRank56Tree000
import BinaryRank56Tree046
import BinaryRank56Tree059

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n731 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set12 set882) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n563 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set12 set883) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact n564 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n731 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n21 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set12 set1025) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 12347911∈X
  · exact n22 c (admitChoice h (req 12347911 hp) (kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n563 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n19 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set12 set1026) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact n20 c (admitChoice h (req 4194271 hp) (kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n21 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n744 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set107 set499) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n746 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set126 set503) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n748 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set143 set415) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n749 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set91 set500) : False := by
  exact c.close set91 set500 h 16636960663 32 4014449544095044511620837562378383747313170250060536990034018118319345183490048 2007224772284816734405079805955724594595911283492678617945077730937292634119819 [270681362219,533443006517] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n747 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set91 set501) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n748 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n749 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n745 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set91 set503) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n746 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n747 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n743 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set91 set505) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n744 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n745 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n751 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set99 set498) : False := by
  exact c.close set99 set498 h 4295032831 32 14954989940282123206633469322243272316877433099078152291603453898129408 7477494972141534048139776472883743882948426733335594916865250962203599 [119611664598,893234169487] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatRank56Midwindow
