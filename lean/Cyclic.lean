import PerfectOneFactorizationK66

/-!
Identification of a packed certificate with a translated starter written
out as a short list. The equality is checked independently of its generator.
-/
namespace Kotzig.Cyclic

abbrev Starter := List (Nat × Nat)

/-- The first occurrence is used. Missing vertices return the sentinel m.
    Only a subsequent theorem about the developed family certifies its validity. -/
def partner (m x : Nat) : Starter → Nat
  | [] => m
  | (a, b) :: rest => if x = a then b else if x = b then a else partner m x rest

/-- The pivot i is matched with infinity m. Otherwise translate a finite
    label back, look up the base partner and translate forward. -/
def mate (s : Starter) (m i x : Nat) : Nat :=
  if x = m then i
  else if x = i then m
  else
    let y := partner m ((x + m - i) % m) s
    if y < m then (y + i) % m else m

def develop (n : Nat) (s : Starter) : Family n :=
  fun i x y => mate s (n - 1) i.val x.val = y.val

def agreesAt (n : Nat) (s : Starter) (c : Certificate) (i : Nat) : Bool :=
  (List.range n).all fun x => c.mate i x == mate s (n - 1) i x

def Agrees (n : Nat) (s : Starter) (c : Certificate) (k : Nat) : Prop :=
  ∀ i, i < k → agreesAt n s c i = true

theorem agrees_zero (n : Nat) (s : Starter) (c : Certificate) : Agrees n s c 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem agrees_succ {n k : Nat} {s : Starter} {c : Certificate}
    (prev : Agrees n s c k) (row : agreesAt n s c k = true) : Agrees n s c (k + 1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
  · exact prev i h
  · exact h.symm ▸ row

theorem agrees_sound {n : Nat} {s : Starter} {c : Certificate}
    (h : Agrees n s c (n - 1)) : c.family n = develop n s := by
  funext i x y
  have hi := h i.val i.isLt
  have hx := List.all_eq_true.mp hi x.val (List.mem_range.mpr x.isLt)
  exact congrArg (· = y.val) (beq_iff_eq.mp hx)

end Kotzig.Cyclic
#print axioms Kotzig.Cyclic.agrees_sound
