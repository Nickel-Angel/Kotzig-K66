import PerfectOneFactorizationK66

/-!
Pairwise Hamiltonian, edge-disjoint perfect matchings. A prefix certificate
also verifies the partition of the complete graph by the entire input family.
No Hamiltonicity assumption is made about any pair outside the prefix.
-/

namespace Kotzig
variable {n k : Nat}

/-- A partial perfect one-factorization in the usual graph-theoretic sense.
    No completability condition is imposed on the remaining edges here. -/
structure PartialP1F (G : Fin k → Graph n) : Prop where
  size : 4 ≤ n
  even : n % 2 = 0
  matching : ∀ i, OneFactor (G i)
  disjoint : ∀ i j, i ≠ j → ∀ x y, G i x y → ¬ G j x y
  perfect : ∀ i j, i ≠ j → HamiltonCycle (union (G i) (G j))

def HasPartialP1F (n k : Nat) : Prop := ∃ G : Fin k → Graph n, PartialP1F G

/-- The first k colours are pairwise compatible in a full edge partition. -/
structure CompatiblePrefix (F : Family n) (k : Nat) : Prop extends OneFactorization F where
  size : 4 ≤ n
  even : n % 2 = 0
  bound : k ≤ n - 1
  compatible : ∀ i j : Fin (n - 1), i.val < k → j.val < k → i ≠ j →
    HamiltonCycle (union (F i) (F j))

variable {F : Family n}

def firstFactors (F : Family n) (k : Nat) (bound : k ≤ n-1) : Fin k → Graph n :=
  fun i => F (i.castLE bound)

theorem CompatiblePrefix.restrict (a : CompatiblePrefix F k) :
    PartialP1F (firstFactors F k a.bound) := by
  have inj (i j : Fin k) (ne : i ≠ j) : i.castLE a.bound ≠ j.castLE a.bound :=
    fun e => ne (Fin.ext (congrArg (fun x : Fin (n-1) => x.val) e))
  refine ⟨a.size, a.even, fun i => a.matching (i.castLE a.bound), ?_, ?_⟩
  · intro i j ne x y hi hj
    have hxy : x ≠ y := by
      intro e
      subst y
      exact (a.matching (i.castLE a.bound)).loopless x hi
    obtain ⟨c, hc⟩ := a.partition x y hxy
    exact inj i j ne (((hc _).mp hi).trans ((hc _).mp hj).symm)
  · intro i j ne
    exact a.compatible _ _ i.isLt j.isLt (inj i j ne)

theorem CompatiblePrefix.exists_partial (a : CompatiblePrefix F k) : HasPartialP1F n k :=
  ⟨_, a.restrict⟩

theorem CompatiblePrefix.full (a : CompatiblePrefix F (n-1)) : P1F F :=
  ⟨a.toOneFactorization, a.size, a.even, fun i j => a.compatible i j i.isLt j.isLt⟩

theorem CompatiblePrefix.take (a : CompatiblePrefix F k) {l : Nat} (le : l ≤ k) :
    CompatiblePrefix F l :=
  ⟨a.toOneFactorization, a.size, a.even, Nat.le_trans le a.bound,
    fun i j hi hj => a.compatible i j (Nat.lt_of_lt_of_le hi le) (Nat.lt_of_lt_of_le hj le)⟩

namespace Certificate
variable {c : Certificate}

/-- Each row proof applies only to the preceding rows. The global partition
    still ranges over all n-1 colours, even for an empty prefix. -/
theorem certify_prefix (size : 4 ≤ n) (even : n % 2 = 0) (bound : k ≤ n-1)
    (h : c.checkPartition n = true) (rows : c.Rows n k) :
    CompatiblePrefix (c.family n) k := by
  have f := partition_sound h
  refine ⟨f, size, even, bound, fun i j hi hj ne => ?_⟩
  apply f.cycle_of_connected (by omega) ne
  rcases Nat.lt_trichotomy j.val i.val with lt | eq | lt
  · exact connected_of_pair h size lt
      (List.all_eq_true.mp (rows i.val hi) j.val (List.mem_range.mpr lt))
  · exact (ne (Fin.ext eq.symm)).elim
  · have swap : union (c.family n i) (c.family n j) = union (c.family n j) (c.family n i) :=
      funext fun _ => funext fun _ => propext or_comm
    rw [swap]
    exact connected_of_pair h size lt
      (List.all_eq_true.mp (rows j.val hj) i.val (List.mem_range.mpr lt))

end Certificate
end Kotzig

#print axioms Kotzig.Certificate.certify_prefix
#print axioms Kotzig.CompatiblePrefix.restrict
#print axioms Kotzig.CompatiblePrefix.exists_partial
#print axioms Kotzig.CompatiblePrefix.full
