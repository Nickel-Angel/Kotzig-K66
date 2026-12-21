import DirectDevelopment
import Direct2016

open Kotzig Kotzig.Certificate Kotzig.Direct
namespace Direct2016Compact
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def group : Kind := .quaternion
def p : Base :=
  [(0, 64), (1, 50), (2, 24), (3, 5), (4, 46), (6, 57),
    (7, 47), (8, 60), (9, 21), (10, 45), (11, 29), (12, 19),
    (13, 42), (14, 36), (15, 39), (16, 49), (17, 48), (18, 33),
    (20, 52), (22, 59), (23, 62), (25, 38), (26, 63), (27, 54),
    (28, 40), (30, 55), (31, 58), (32, 65), (34, 56), (35, 37),
    (41, 53), (43, 61), (44, 51)]
def q : Base :=
  [(0, 24), (1, 47), (2, 23), (3, 8), (4, 52), (5, 17),
    (6, 63), (7, 37), (9, 26), (10, 38), (11, 61), (12, 18),
    (13, 59), (14, 19), (15, 54), (16, 65), (20, 27), (21, 55),
    (22, 58), (25, 30), (28, 29), (31, 49), (32, 64), (33, 53),
    (34, 60), (35, 62), (36, 43), (39, 50), (40, 48), (41, 46),
    (42, 57), (44, 45), (51, 56)]

theorem ag0 : Agrees group p q Direct2016.cert 0 := agrees_zero _ _ _ _
theorem ag1 : Agrees group p q Direct2016.cert 1 := agrees_succ ag0 (by decide +kernel)
theorem ag2 : Agrees group p q Direct2016.cert 2 := agrees_succ ag1 (by decide +kernel)
theorem ag3 : Agrees group p q Direct2016.cert 3 := agrees_succ ag2 (by decide +kernel)
theorem ag4 : Agrees group p q Direct2016.cert 4 := agrees_succ ag3 (by decide +kernel)
theorem ag5 : Agrees group p q Direct2016.cert 5 := agrees_succ ag4 (by decide +kernel)
theorem ag6 : Agrees group p q Direct2016.cert 6 := agrees_succ ag5 (by decide +kernel)
theorem ag7 : Agrees group p q Direct2016.cert 7 := agrees_succ ag6 (by decide +kernel)
theorem ag8 : Agrees group p q Direct2016.cert 8 := agrees_succ ag7 (by decide +kernel)
theorem ag9 : Agrees group p q Direct2016.cert 9 := agrees_succ ag8 (by decide +kernel)
theorem ag10 : Agrees group p q Direct2016.cert 10 := agrees_succ ag9 (by decide +kernel)
theorem ag11 : Agrees group p q Direct2016.cert 11 := agrees_succ ag10 (by decide +kernel)
theorem ag12 : Agrees group p q Direct2016.cert 12 := agrees_succ ag11 (by decide +kernel)
theorem ag13 : Agrees group p q Direct2016.cert 13 := agrees_succ ag12 (by decide +kernel)
theorem ag14 : Agrees group p q Direct2016.cert 14 := agrees_succ ag13 (by decide +kernel)
theorem ag15 : Agrees group p q Direct2016.cert 15 := agrees_succ ag14 (by decide +kernel)
theorem ag16 : Agrees group p q Direct2016.cert 16 := agrees_succ ag15 (by decide +kernel)
theorem ag17 : Agrees group p q Direct2016.cert 17 := agrees_succ ag16 (by decide +kernel)
theorem ag18 : Agrees group p q Direct2016.cert 18 := agrees_succ ag17 (by decide +kernel)
theorem ag19 : Agrees group p q Direct2016.cert 19 := agrees_succ ag18 (by decide +kernel)
theorem ag20 : Agrees group p q Direct2016.cert 20 := agrees_succ ag19 (by decide +kernel)
theorem ag21 : Agrees group p q Direct2016.cert 21 := agrees_succ ag20 (by decide +kernel)
theorem ag22 : Agrees group p q Direct2016.cert 22 := agrees_succ ag21 (by decide +kernel)
theorem ag23 : Agrees group p q Direct2016.cert 23 := agrees_succ ag22 (by decide +kernel)
theorem ag24 : Agrees group p q Direct2016.cert 24 := agrees_succ ag23 (by decide +kernel)
theorem ag25 : Agrees group p q Direct2016.cert 25 := agrees_succ ag24 (by decide +kernel)
theorem ag26 : Agrees group p q Direct2016.cert 26 := agrees_succ ag25 (by decide +kernel)
theorem ag27 : Agrees group p q Direct2016.cert 27 := agrees_succ ag26 (by decide +kernel)
theorem ag28 : Agrees group p q Direct2016.cert 28 := agrees_succ ag27 (by decide +kernel)
theorem ag29 : Agrees group p q Direct2016.cert 29 := agrees_succ ag28 (by decide +kernel)
theorem ag30 : Agrees group p q Direct2016.cert 30 := agrees_succ ag29 (by decide +kernel)
theorem ag31 : Agrees group p q Direct2016.cert 31 := agrees_succ ag30 (by decide +kernel)
theorem ag32 : Agrees group p q Direct2016.cert 32 := agrees_succ ag31 (by decide +kernel)
theorem ag33 : Agrees group p q Direct2016.cert 33 := agrees_succ ag32 (by decide +kernel)
theorem ag34 : Agrees group p q Direct2016.cert 34 := agrees_succ ag33 (by decide +kernel)
theorem ag35 : Agrees group p q Direct2016.cert 35 := agrees_succ ag34 (by decide +kernel)
theorem ag36 : Agrees group p q Direct2016.cert 36 := agrees_succ ag35 (by decide +kernel)
theorem ag37 : Agrees group p q Direct2016.cert 37 := agrees_succ ag36 (by decide +kernel)
theorem ag38 : Agrees group p q Direct2016.cert 38 := agrees_succ ag37 (by decide +kernel)
theorem ag39 : Agrees group p q Direct2016.cert 39 := agrees_succ ag38 (by decide +kernel)
theorem ag40 : Agrees group p q Direct2016.cert 40 := agrees_succ ag39 (by decide +kernel)
theorem ag41 : Agrees group p q Direct2016.cert 41 := agrees_succ ag40 (by decide +kernel)
theorem ag42 : Agrees group p q Direct2016.cert 42 := agrees_succ ag41 (by decide +kernel)
theorem ag43 : Agrees group p q Direct2016.cert 43 := agrees_succ ag42 (by decide +kernel)
theorem ag44 : Agrees group p q Direct2016.cert 44 := agrees_succ ag43 (by decide +kernel)
theorem ag45 : Agrees group p q Direct2016.cert 45 := agrees_succ ag44 (by decide +kernel)
theorem ag46 : Agrees group p q Direct2016.cert 46 := agrees_succ ag45 (by decide +kernel)
theorem ag47 : Agrees group p q Direct2016.cert 47 := agrees_succ ag46 (by decide +kernel)
theorem ag48 : Agrees group p q Direct2016.cert 48 := agrees_succ ag47 (by decide +kernel)
theorem ag49 : Agrees group p q Direct2016.cert 49 := agrees_succ ag48 (by decide +kernel)
theorem ag50 : Agrees group p q Direct2016.cert 50 := agrees_succ ag49 (by decide +kernel)
theorem ag51 : Agrees group p q Direct2016.cert 51 := agrees_succ ag50 (by decide +kernel)
theorem ag52 : Agrees group p q Direct2016.cert 52 := agrees_succ ag51 (by decide +kernel)
theorem ag53 : Agrees group p q Direct2016.cert 53 := agrees_succ ag52 (by decide +kernel)
theorem ag54 : Agrees group p q Direct2016.cert 54 := agrees_succ ag53 (by decide +kernel)
theorem ag55 : Agrees group p q Direct2016.cert 55 := agrees_succ ag54 (by decide +kernel)
theorem ag56 : Agrees group p q Direct2016.cert 56 := agrees_succ ag55 (by decide +kernel)
theorem ag57 : Agrees group p q Direct2016.cert 57 := agrees_succ ag56 (by decide +kernel)
theorem ag58 : Agrees group p q Direct2016.cert 58 := agrees_succ ag57 (by decide +kernel)
theorem ag59 : Agrees group p q Direct2016.cert 59 := agrees_succ ag58 (by decide +kernel)
theorem ag60 : Agrees group p q Direct2016.cert 60 := agrees_succ ag59 (by decide +kernel)
theorem ag61 : Agrees group p q Direct2016.cert 61 := agrees_succ ag60 (by decide +kernel)
theorem ag62 : Agrees group p q Direct2016.cert 62 := agrees_succ ag61 (by decide +kernel)
theorem ag63 : Agrees group p q Direct2016.cert 63 := agrees_succ ag62 (by decide +kernel)
theorem ag64 : Agrees group p q Direct2016.cert 64 := agrees_succ ag63 (by decide +kernel)
theorem ag65 : Agrees group p q Direct2016.cert 65 := agrees_succ ag64 (by decide +kernel)

theorem agreement : Direct2016.cert.family 66 = develop group p q :=
  agrees_sound ag65
#print axioms agreement
theorem fromBases : ExactScore (develop group p q) 2016 ∧
    ¬ P1F (develop group p q) := by
  rw [← agreement]
  exact ⟨Direct2016.result, Direct2016.imperfect⟩
#print axioms fromBases
end Direct2016Compact
