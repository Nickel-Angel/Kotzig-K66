import Restricted
import NearK66

open Kotzig Kotzig.Certificate Kotzig.Multiplier

namespace Candidate66

/-- The 32 pairs in NearK66 really are fixed by multiplication by 16. -/
theorem invariant : FixesBase (Cyclic.develop 66 starter) 16 := by
  rw [← agreement]
  unfold FixesBase Certificate.family
  decide +kernel

/-- Exact extremal result in the multiplier-16 class, including the witness. -/
theorem restricted_optimum :
    (FixesBase (Cyclic.develop 66 starter) 16 ∧
      ExactScore (Cyclic.develop 66 starter) 1950 ∧ ¬ P1F (Cyclic.develop 66 starter)) ∧
    (∀ s : Cyclic.Starter, ∀ k : Nat, FixesBase (Cyclic.develop 66 s) 16 →
      ExactScore (Cyclic.develop 66 s) k → k ≤ 1950) :=
  ⟨⟨invariant, fromStarter⟩, fun _ _ hm scoreF => starter_bound scoreF hm⟩

end Candidate66

#print axioms Candidate66.restricted_optimum
