import BinaryWieferichPart00
import BinaryWieferichPart01
import BinaryWieferichPart02
import BinaryWieferichPart03
import BinaryWieferichPart04
import BinaryWieferichPart05
import BinaryWieferichPart06
import BinaryWieferichPart07
import BinaryWieferichPart08
import BinaryWieferichPart09
import BinaryWieferichPart10
import BinaryWieferichPart11
import BinaryWieferichPart12

namespace FermatBinaryLiftTable

set_option maxRecDepth 12000 in
private theorem verified (i:Fin 130) : block i.val=true := by
  fin_cases i
  · exact checked000
  · exact checked001
  · exact checked002
  · exact checked003
  · exact checked004
  · exact checked005
  · exact checked006
  · exact checked007
  · exact checked008
  · exact checked009
  · exact checked010
  · exact checked011
  · exact checked012
  · exact checked013
  · exact checked014
  · exact checked015
  · exact checked016
  · exact checked017
  · exact checked018
  · exact checked019
  · exact checked020
  · exact checked021
  · exact checked022
  · exact checked023
  · exact checked024
  · exact checked025
  · exact checked026
  · exact checked027
  · exact checked028
  · exact checked029
  · exact checked030
  · exact checked031
  · exact checked032
  · exact checked033
  · exact checked034
  · exact checked035
  · exact checked036
  · exact checked037
  · exact checked038
  · exact checked039
  · exact checked040
  · exact checked041
  · exact checked042
  · exact checked043
  · exact checked044
  · exact checked045
  · exact checked046
  · exact checked047
  · exact checked048
  · exact checked049
  · exact checked050
  · exact checked051
  · exact checked052
  · exact checked053
  · exact checked054
  · exact checked055
  · exact checked056
  · exact checked057
  · exact checked058
  · exact checked059
  · exact checked060
  · exact checked061
  · exact checked062
  · exact checked063
  · exact checked064
  · exact checked065
  · exact checked066
  · exact checked067
  · exact checked068
  · exact checked069
  · exact checked070
  · exact checked071
  · exact checked072
  · exact checked073
  · exact checked074
  · exact checked075
  · exact checked076
  · exact checked077
  · exact checked078
  · exact checked079
  · exact checked080
  · exact checked081
  · exact checked082
  · exact checked083
  · exact checked084
  · exact checked085
  · exact checked086
  · exact checked087
  · exact checked088
  · exact checked089
  · exact checked090
  · exact checked091
  · exact checked092
  · exact checked093
  · exact checked094
  · exact checked095
  · exact checked096
  · exact checked097
  · exact checked098
  · exact checked099
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127
  · exact checked128
  · exact checked129

theorem window {p:ℕ} (lo:40423≤p) (hi:p<17000000) (cd:32∣p-1) :
    ¬(2^(p-1) ≡ 1 [MOD p^2]) := by
  obtain ⟨j,hj⟩:=cd
  let i:=j-1264
  have shape:p=32*(1264+i)+1:=by dsimp [i]; omega
  have upper:i<529986:=by dsimp [i]; omega
  have blocki:=verified ⟨i/4096,by omega⟩
  have rowi:=List.all_eq_true.mp blocki ((i/64)%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have celli:=List.all_eq_true.mp rowi (i%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change cell (64*(64*(i/4096)+(i/64)%64)+i%64)=true at celli
  rw [show 64*(64*(i/4096)+(i/64)%64)+i%64=i by omega] at celli
  have test:=reflect celli (by omega)
  change ¬(2^(32*(1264+i)+1-1) ≡ 1 [MOD (32*(1264+i)+1)^2]) at test
  rwa [←shape] at test

end FermatBinaryLiftTable
