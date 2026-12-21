import Assessment
import Multiplier

/-!
For multiplier 16, all colour pairs in the same residue class mod 13 are
forced failures. This is a bound for that symmetry class, not for all P1Fs.
-/

namespace Kotzig.Multiplier
open Certificate

def around (i : I) := compose (shift (65 - ((15 * i.val) % 65))) (mult 16)

theorem around_fixed : ∀ i j : I, i.val % 13 = j.val % 13 →
    (around i).f i = i ∧ (around i).f j = j ∧ (around i).v 65 = 65 ∧
    ((around i).v 0 ≠ 0 ∨ (around i).v 1 ≠ 1) := by
  decide +kernel

theorem forced_failure {F : Family 66} (f : OneFactorization F)
    (tr : Translations F) (hm : FixesBase F 16)
    {i j : I} (same : i.val % 13 = j.val % 13) :
    ¬ HamiltonCycle (union (F i) (F j)) := by
  intro cyc
  have act : Preserves F (around i) := (tr _).comp (preserves_of_base tr hm)
  obtain ⟨hi, hj, hx, moved⟩ := around_fixed i j same
  have all := fixed_all f act cyc hi hj hx
  exact moved.elim (fun h => h (all 0)) (fun h => h (all 1))

private theorem count_mono {a b : Nat → Bool} (l : List Nat)
    (h : ∀ i ∈ l, a i = true → b i = true) : l.countP a ≤ l.countP b := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    rw [List.countP_cons, List.countP_cons]
    apply Nat.add_le_add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    by_cases ha : a i = true
    · rw [ite_eq_left ha, ite_eq_left (h i List.mem_cons_self ha)]
      exact Nat.le_refl _
    · rw [ite_eq_right ha]
      exact Nat.zero_le _

private theorem sum_mono {a b : Nat → Nat} (l : List Nat)
    (h : ∀ i ∈ l, a i ≤ b i) : (l.map a).sum ≤ (l.map b).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

def allowed (i j : Nat) : Bool := i % 13 != j % 13

theorem max_count : ((List.range 65).map fun i => (List.range i).countP (allowed i)).sum =
    1950 := by decide +kernel

theorem upper_bound {F : Family 66} {k : Nat} (scoreF : ExactScore F k)
    (tr : Translations F) (hm : FixesBase F 16) : k ≤ 1950 := by
  obtain ⟨f, b, count, corr⟩ := scoreF
  rw [← count, ← max_count]
  apply sum_mono
  intro i hi
  have h65 : i < 65 := List.mem_range.mp hi
  apply count_mono
  intro j hj hmark
  have hji : j < i := List.mem_range.mp hj
  have cyc := (corr ⟨i, h65⟩ ⟨j, Nat.lt_trans hji h65⟩ hji).mpr hmark
  exact bne_iff_ne.mpr (fun he => forced_failure f tr hm he cyc)

theorem starter_bound {s : Cyclic.Starter} {k : Nat} (scoreF : ExactScore (Cyclic.develop 66 s) k)
    (hm : FixesBase (Cyclic.develop 66 s) 16) : k ≤ 1950 :=
  upper_bound scoreF (translated s) hm

end Kotzig.Multiplier

#print axioms Kotzig.Multiplier.starter_bound
