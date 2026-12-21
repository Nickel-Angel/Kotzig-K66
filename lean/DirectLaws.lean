import DirectDevelopment

/-! Supplementary group laws for the numeric multiplication formulas. -/
namespace Kotzig.Direct

structure GroupLaws (g : Kind) : Prop where
  closed : ∀ x y, x < 32 → y < 32 → mul g x y < 32
  unit : ∀ x, x < 32 → mul g 0 x = x ∧ mul g x 0 = x
  inverse : ∀ x, x < 32 → inv g x < 32 ∧ mul g (inv g x) x = 0 ∧ mul g x (inv g x) = 0
  assoc : ∀ x y z, x < 32 → y < 32 → z < 32 →
    mul g (mul g x y) z = mul g x (mul g y z)

def checkLaws (g : Kind) : Bool :=
  (List.range 32).all fun x =>
    ((mul g 0 x == x) && (mul g x 0 == x)) &&
    (decide (inv g x < 32) && (mul g (inv g x) x == 0) && (mul g x (inv g x) == 0)) &&
    ((List.range 32).all fun y =>
       decide (mul g x y < 32) &&
       ((List.range 32).all fun z => mul g (mul g x y) z == mul g x (mul g y z)))

set_option maxHeartbeats 8000000 in
theorem checkLaws_true (g : Kind) : checkLaws g = true := by
  cases g <;> decide +kernel

theorem group_laws (g : Kind) : GroupLaws g := by
  have h := checkLaws_true g
  simp only [checkLaws, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact ⟨fun x y hx hy => ((h x hx).2 y hy).1,
    fun x hx => (h x hx).1.1,
    fun x hx => ⟨(h x hx).1.2.1.1, (h x hx).1.2.1.2, (h x hx).1.2.2⟩,
    fun x y z hx hy hz => ((h x hx).2 y hy).2 z hz⟩

end Kotzig.Direct

#print axioms Kotzig.Direct.group_laws
