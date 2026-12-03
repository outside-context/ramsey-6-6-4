import RamseyData
import Check0
import Check1
import Check2
import Check3
import Check4
import Check5
import Check6
import Check7

namespace Ramsey664

theorem checkRep_of_mem {r : Nat} (hr : r ∈ repList) : checkRep r = true := by
  simp only [repList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRep_2
  · exact checkRep_3
  · exact checkRep_4
  · exact checkRep_5
  · exact checkRep_6
  · exact checkRep_7
  · exact checkRep_8
  · exact checkRep_9
  · exact checkRep_10
  · exact checkRep_11
  · exact checkRep_12
  · exact checkRep_13
  · exact checkRep_14
  · exact checkRep_15
  · exact checkRep_16
  · exact checkRep_17
  · exact checkRep_18
  · exact checkRep_19
  · exact checkRep_20
  · exact checkRep_21
  · exact checkRep_22
  · exact checkRep_23
  · exact checkRep_24
  · exact checkRep_25
  · exact checkRep_26
  · exact checkRep_27
  · exact checkRep_28
  · exact checkRep_29
  · exact checkRep_32
  · exact checkRep_33
  · exact checkRep_34
  · exact checkRep_37
  · exact checkRep_38
  · exact checkRep_39
  · exact checkRep_40
  · exact checkRep_41
  · exact checkRep_44
  · exact checkRep_47
  · exact checkRep_48
  · exact checkRep_49
  · exact checkRep_50
  · exact checkRep_51
  · exact checkRep_52
  · exact checkRep_53
  · exact checkRep_54
  · exact checkRep_55
  · exact checkRep_56
  · exact checkRep_57
  · exact checkRep_58
  · exact checkRep_59
  · exact checkRep_60
  · exact checkRep_61
  · exact checkRep_62
  · exact checkRep_65
  · exact checkRep_66
  · exact checkRep_67
  · exact checkRep_68
  · exact checkRep_72
  · exact checkRep_73
  · exact checkRep_74
  · exact checkRep_75
  · exact checkRep_76
  · exact checkRep_77
  · exact checkRep_78
  · exact checkRep_82
  · exact checkRep_85
  · exact checkRep_107
  · exact checkRep_108
  · exact checkRep_109
  · exact checkRep_115
  · exact checkRep_116
  · exact checkRep_117
  · exact checkRep_118
  · exact checkRep_119
  · exact checkRep_120
  · exact checkRep_128
  · exact checkRep_129
  · exact checkRep_130
  · exact checkRep_131
  · exact checkRep_132
  · exact checkRep_133
  · exact checkRep_134
  · exact checkRep_135
  · exact checkRep_140
  · exact checkRep_141
  · exact checkRep_144
  · exact checkRep_145
  · exact checkRep_146
  · exact checkRep_147
  · exact checkRep_157
  · exact checkRep_161
  · exact checkRep_165
  · exact checkRep_171
  · exact checkRep_175
  · exact checkRep_181
  · exact checkRep_186
  · exact checkRep_189
  · exact checkRep_190
  · exact checkRep_195
  · exact checkRep_198
  · exact checkRep_201
  · exact checkRep_202
  · exact checkRep_203
  · exact checkRep_212
  · exact checkRep_213
  · exact checkRep_217

end Ramsey664
