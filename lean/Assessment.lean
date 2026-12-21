import PerfectOneFactorizationK66

/-!
Exact scores for imperfect one-factorizations. A failed descent test is
insufficient evidence of disconnection. Each negative case instead supplies
a nonconstant label preserved by both matchings.
-/
namespace Kotzig
namespace Certificate

abbrev Marks := List Nat

def marked (b : Marks) (i j : Nat) : Bool := (b.getD i 0).testBit j

def score (n : Nat) (b : Marks) : Nat :=
  ((List.range (n - 1)).map fun i => (List.range i).countP (marked b i)).sum

/-- Count precisely one orientation of every unordered pair of distinct colours. -/
def ExactScore {n : Nat} (F : Family n) (k : Nat) : Prop :=
  OneFactorization F ∧ ∃ b : Marks, score n b = k ∧
    ∀ i j : Fin (n - 1), j.val < i.val →
      (HamiltonCycle (union (F i) (F j)) ↔ marked b i.val j.val = true)

def checkCut (c : Certificate) (n i j : Nat) : Bool :=
  ((List.range n).any fun x => c.rank i j x != c.rank i j 0) &&
  ((List.range n).all fun x =>
    (c.rank i j x == c.rank i j (c.mate i x)) &&
    (c.rank i j x == c.rank i j (c.mate j x)))

def checkReportRow (c : Certificate) (n : Nat) (b : Marks) (i : Nat) : Bool :=
  (List.range i).all fun j =>
    if marked b i j then (List.range n).all (c.checkDescent i j)
    else c.checkCut n i j

def Report (c : Certificate) (n : Nat) (b : Marks) (k : Nat) : Prop :=
  ∀ i, i < k → c.checkReportRow n b i = true

theorem report_zero (c : Certificate) (n : Nat) (b : Marks) : c.Report n b 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

variable {c : Certificate} {n k : Nat} {b : Marks}

theorem report_succ (prev : c.Report n b k) (row : c.checkReportRow n b k = true) :
    c.Report n b (k + 1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
  · exact prev i h
  · exact h.symm ▸ row

theorem cut_sound {i j : Fin (n - 1)} (hn : 4 ≤ n)
    (h : c.checkCut n i.val j.val = true) :
    ¬ HamiltonCycle (union (c.family n i) (c.family n j)) := by
  intro cyc
  rw [checkCut, Bool.and_eq_true] at h
  obtain ⟨x, hx, diff⟩ := List.any_eq_true.mp h.1
  have const : ∀ a d : Fin n, Reach (union (c.family n i) (c.family n j)) a d →
      c.rank i.val j.val a.val = c.rank i.val j.val d.val := by
    intro a d path
    induction path with
    | refl => rfl
    | @step y z _ e ih =>
      have hy := List.all_eq_true.mp h.2 y.val (List.mem_range.mpr y.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hy
      apply ih.trans
      rcases e with e | e
      · exact hy.1.trans (congrArg (c.rank i.val j.val) e)
      · exact hy.2.trans (congrArg (c.rank i.val j.val) e)
  have eq := const ⟨x, List.mem_range.mp hx⟩ ⟨0, by omega⟩ (cyc.connected _ _)
  exact (bne_iff_ne.mp diff) eq

theorem score_sound (hn : 4 ≤ n) (hp : c.checkPartition n = true)
    (report : c.Report n b (n - 1)) (count : score n b = k) :
    ExactScore (c.family n) k := by
  have f := partition_sound hp
  refine ⟨f, b, count, fun i j lt => ?_⟩
  have pair := List.all_eq_true.mp (report i.val i.isLt) j.val (List.mem_range.mpr lt)
  cases hb : marked b i.val j.val with
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at pair
    exact ⟨fun cyc => (cut_sound hn pair cyc).elim, fun eq => (Bool.false_ne_true eq).elim⟩
  | true =>
    simp only [hb, ite_true] at pair
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    apply f.cycle_of_connected (by omega) (Fin.ne_of_val_ne (Nat.ne_of_gt lt))
    exact connected_of_pair hp hn lt pair

end Certificate
end Kotzig

#print axioms Kotzig.Certificate.score_sound
