import Partial

-- Packed colour order in the input, starting at 0: [0, 1, 2, 3, 4, 5, 6, 7, 8]
open Kotzig Kotzig.Certificate
namespace Partial10x3
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

noncomputable def ranks0 : List Nat := []
noncomputable def ranks1 : List Nat := [0x1030205040304010200]
noncomputable def ranks2 : List Nat := [0x1030304020105020400,
  0x2050203040104010300]

noncomputable def cert : Certificate where
  mates := [0x10203040506070809,
  0x1030405060708000902,
  0x2050607080001090304,
  0x3070800010209040506,
  0x4000102030905060708,
  0x5020304090607080001,
  0x6040509070800010203,
  0x7060908000102030405,
  0x8090001020304050607]
  colours := [0x40803070206010500,
  0x1000408030702060005,
  0x2050004080307000601,
  0x3010500040800070206,
  0x4060105000008030702,
  0x5020601000004080307,
  0x6070200010500040803,
  0x7030002060105000408,
  0x8000307020601050004,
  0x80706050403020100]
  ranks := [ranks0,
  ranks1,
  ranks2]

theorem partition : cert.checkPartition 10 = true := by decide +kernel
theorem row0 : cert.Rows 10 0 := rows_zero _ _
theorem row1 : cert.Rows 10 1 := rows_succ row0 (by decide +kernel)
theorem row2 : cert.Rows 10 2 := rows_succ row1 (by decide +kernel)
theorem row3 : cert.Rows 10 3 := rows_succ row2 (by decide +kernel)
theorem verified : CompatiblePrefix (cert.family 10) 3 :=
  certify_prefix (by decide) (by decide) (by decide) partition row3
theorem result : HasPartialP1F 10 3 := verified.exists_partial
#print axioms verified
#print axioms result
end Partial10x3
