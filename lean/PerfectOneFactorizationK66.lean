import Std

/-!
A certificate for the complete graph on n vertices (n, not half its order).
Everything below the graph definitions is a sufficient test with a proof of
soundness. No search procedure or external proof checker is trusted.
-/

namespace Kotzig

/-- Adjacency relation on the labelled vertex set of K_n. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Prop

abbrev Family (n : Nat) := Fin (n - 1) → Graph n

variable {n : Nat}

def complete (n : Nat) : Graph n := fun x y => x ≠ y

def union (G H : Graph n) : Graph n := fun x y => G x y ∨ H x y

structure Simple (G : Graph n) : Prop where
  loopless : ∀ x, ¬ G x x
  symm : ∀ {x y}, G x y → G y x

structure OneFactor (G : Graph n) : Prop extends Simple G where
  mate : ∀ x, ∃ y, ∀ z, G x z ↔ z = y

inductive Reach (G : Graph n) (x : Fin n) : Fin n → Prop
  | refl : Reach G x x
  | step {y z} : Reach G x y → G y z → Reach G x z

/-- A finite simple graph is a single spanning cycle iff it is connected
    and every vertex has exactly two distinct neighbours. -/
structure HamiltonCycle (G : Graph n) : Prop extends Simple G where
  size : 3 ≤ n
  connected : ∀ x y, Reach G x y
  degreeTwo : ∀ x, ∃ a b, a ≠ b ∧ ∀ y, G x y ↔ y = a ∨ y = b

structure OneFactorization (F : Family n) : Prop where
  matching : ∀ i, OneFactor (F i)
  partition : ∀ x y, complete n x y → ∃ i, ∀ j, F j x y ↔ j = i

structure P1F (F : Family n) : Prop extends OneFactorization F where
  size : 4 ≤ n
  even : n % 2 = 0
  perfect : ∀ i j, i ≠ j → HamiltonCycle (union (F i) (F j))

def HasP1F (n : Nat) : Prop := ∃ F : Family n, P1F F

theorem Reach.trans {G : Graph n} {x y z} (h : Reach G x y) (k : Reach G y z) :
    Reach G x z := by
  induction k with
  | refl => exact h
  | step _ e ih => exact .step ih e

theorem Reach.reverse {G : Graph n} (s : Simple G) {x y} (h : Reach G x y) :
    Reach G y x := by
  induction h with
  | refl => exact .refl
  | step _ e ih => exact Reach.trans (.step .refl (s.symm e)) ih

/-- A rank may be any natural number. Each vertex except the root must
    have a neighbour of smaller rank, so every component contains the root. -/
theorem connected_of_descent {G : Graph n} (s : Simple G) (root : Fin n)
    (rank : Fin n → Nat)
    (down : ∀ x, x ≠ root → ∃ y, G x y ∧ rank y < rank x) :
    ∀ x y, Reach G x y := by
  have toRoot (x : Fin n) : Reach G x root := by
    induction h : rank x using Nat.strongRecOn generalizing x with
    | ind k ih =>
      by_cases hxr : x = root
      · subst x
        exact .refl
      obtain ⟨y, e, lt⟩ := down x hxr
      exact Reach.trans (.step .refl e) (ih (rank y) (h ▸ lt) y rfl)
  exact fun x y => (toRoot x).trans ((toRoot y).reverse s)

theorem OneFactorization.cycle_of_connected {F : Family n} (f : OneFactorization F)
    (sz : 3 ≤ n) {i j} (ne : i ≠ j)
    (con : ∀ x y, Reach (union (F i) (F j)) x y) :
    HamiltonCycle (union (F i) (F j)) := by
  have a := f.matching i
  have b := f.matching j
  refine ⟨⟨fun x => ?_, fun {x y} => ?_⟩, sz, con, ?_⟩
  · exact fun h => h.elim (a.loopless x) (b.loopless x)
  · exact fun h => Or.imp a.symm b.symm h
  · intro x
    obtain ⟨u, hu⟩ := a.mate x
    obtain ⟨v, hv⟩ := b.mate x
    refine ⟨u, v, ?_, fun y => or_congr (hu y) (hv y)⟩
    intro eq
    have hx : F i x u := (hu u).mpr rfl
    have hxu : x ≠ u := fun e => a.loopless x (e.symm ▸ hx)
    obtain ⟨k, hk⟩ := f.partition x u hxu
    exact ne (((hk i).mp hx).trans ((hk j).mp ((hv u).mpr eq)).symm)

/-- Rows are packed as natural numbers with one byte per entry,
    least significant byte first. The values are *not* reduced modulo n.
    The checker explicitly verifies all relevant endpoint and colour bounds. -/
def entry (row index : Nat) : Nat := (row >>> (8 * index)) % 256

structure Certificate where
  mates : List Nat
  colours : List Nat
  ranks : List (List Nat)

namespace Certificate

def mate (c : Certificate) (i x : Nat) := entry (c.mates.getD i 0) x

def colour (c : Certificate) (x y : Nat) := entry (c.colours.getD x 0) y

def rank (c : Certificate) (i j x : Nat) :=
  entry ((c.ranks.getD i []).getD j 0) x

def family (c : Certificate) (n : Nat) : Family n :=
  fun i x y => c.mate i.val x.val = y.val

/-- Left inverse of the colour table, fixed-point freedom and involutivity. -/
def checkMate (c : Certificate) (n i x : Nat) : Bool :=
  let y := c.mate i x
  decide (y < n) && decide (x ≠ y) && (c.mate i y == x) && (c.colour x y == i)

/-- Every edge of K_n has a colour whose matching contains that edge. -/
def checkEdge (c : Certificate) (n x y : Nat) : Bool :=
  let i := c.colour x y
  (x == y) || (decide (i < n - 1) && (c.mate i x == y))

def checkPartition (c : Certificate) (n : Nat) : Bool :=
  ((List.range (n - 1)).all fun i => (List.range n).all (c.checkMate n i)) &&
  ((List.range n).all fun x => (List.range n).all (c.checkEdge n x))

def checkDescent (c : Certificate) (i j x : Nat) : Bool :=
  (x == 0) || decide (c.rank i j (c.mate i x) < c.rank i j x) ||
    decide (c.rank i j (c.mate j x) < c.rank i j x)

def checkRow (c : Certificate) (n i : Nat) : Bool :=
  (List.range i).all fun j => (List.range n).all (c.checkDescent i j)

/-- A row can be certified independently, then appended by rows_succ. -/
def Rows (c : Certificate) (n k : Nat) : Prop := ∀ i, i < k → c.checkRow n i = true

theorem rows_zero (c : Certificate) (n : Nat) : c.Rows n 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem rows_succ {c : Certificate} {n k : Nat}
    (prev : c.Rows n k) (row : c.checkRow n k = true) : c.Rows n (k + 1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
  · exact prev i h
  · exact h.symm ▸ row

variable {c : Certificate}

theorem mate_spec (h : c.checkPartition n = true) (i : Fin (n - 1)) (x : Fin n) :
    c.mate i.val x.val < n ∧ x.val ≠ c.mate i.val x.val ∧
    c.mate i.val (c.mate i.val x.val) = x.val ∧
    c.colour x.val (c.mate i.val x.val) = i.val := by
  rw [checkPartition, Bool.and_eq_true] at h
  have hi := List.all_eq_true.mp h.1 i.val (List.mem_range.mpr i.isLt)
  have hx := List.all_eq_true.mp hi x.val (List.mem_range.mpr x.isLt)
  simp only [checkMate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩

theorem partition_sound (h : c.checkPartition n = true) : OneFactorization (c.family n) := by
  constructor
  · intro i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x e
      exact (mate_spec h i x).2.1 (Eq.symm e)
    · intro x y e
      change c.mate i.val x.val = y.val at e
      change c.mate i.val y.val = x.val
      rw [← e]
      exact (mate_spec h i x).2.2.1
    · intro x
      refine ⟨⟨c.mate i.val x.val, (mate_spec h i x).1⟩, fun z => ?_⟩
      exact ⟨fun e => Fin.ext (Eq.symm e), fun e => congrArg Fin.val e.symm⟩
  · intro x y ne
    have hh := h
    rw [checkPartition, Bool.and_eq_true] at hh
    have hx := List.all_eq_true.mp hh.2 x.val (List.mem_range.mpr x.isLt)
    have hy := List.all_eq_true.mp hx y.val (List.mem_range.mpr y.isLt)
    simp only [checkEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hy
    obtain ⟨hc, he⟩ := hy.resolve_left (fun e => ne (Fin.ext e))
    refine ⟨⟨c.colour x.val y.val, hc⟩, fun j => ⟨?_, ?_⟩⟩
    · intro e
      have hj := (mate_spec h j x).2.2.2
      change c.mate j.val x.val = y.val at e
      rw [e] at hj
      exact Fin.ext hj.symm
    · intro e
      subst j
      exact he

theorem connected_of_pair (h : c.checkPartition n = true) (hn : 4 ≤ n)
    {i j : Fin (n - 1)} (_lt : j.val < i.val) (pair : (List.range n).all (c.checkDescent i.val j.val) = true) :
    ∀ x y, Reach (union (c.family n i) (c.family n j)) x y := by
  have a := (partition_sound h).matching i
  have b := (partition_sound h).matching j
  have s : Simple (union (c.family n i) (c.family n j)) :=
    ⟨fun x e => e.elim (a.loopless x) (b.loopless x), fun e => Or.imp a.symm b.symm e⟩
  apply connected_of_descent s ⟨0, by omega⟩ (fun x => c.rank i.val j.val x.val)
  intro x ne

  have hx := List.all_eq_true.mp pair x.val (List.mem_range.mpr x.isLt)
  simp only [checkDescent, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
  rcases hx with (e | e) | e
  · exact (ne (Fin.ext e)).elim
  · exact ⟨⟨_, (mate_spec h i x).1⟩, Or.inl rfl, e⟩
  · exact ⟨⟨_, (mate_spec h j x).1⟩, Or.inr rfl, e⟩

theorem certify (size : 4 ≤ n) (even : n % 2 = 0)
    (h : c.checkPartition n = true) (rows : c.Rows n (n - 1)) : P1F (c.family n) := by
  have f := partition_sound h
  refine ⟨f, size, even, fun i j ne => ?_⟩
  apply f.cycle_of_connected (by omega) ne
  rcases Nat.lt_trichotomy j.val i.val with lt | eq | lt
  · exact connected_of_pair h size lt (List.all_eq_true.mp (rows i.val i.isLt) j.val (List.mem_range.mpr lt))
  · exact (ne (Fin.ext eq.symm)).elim
  · have swap : union (c.family n i) (c.family n j) = union (c.family n j) (c.family n i) :=
      funext fun _ => funext fun _ => propext or_comm
    rw [swap]
    exact connected_of_pair h size lt (List.all_eq_true.mp (rows j.val j.isLt) i.val (List.mem_range.mpr lt))

theorem certifyK66 (c : Certificate) (h : c.checkPartition 66 = true) (rows : c.Rows 66 65) :
    HasP1F 66 :=
  ⟨c.family 66, certify (by decide) (by decide) h rows⟩

end Certificate
end Kotzig

#print axioms Kotzig.Certificate.partition_sound
#print axioms Kotzig.Certificate.certify
#print axioms Kotzig.Certificate.certifyK66
