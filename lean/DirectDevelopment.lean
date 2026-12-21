import Cyclic

/-!
Development on two copies of C32 or Q32 and two fixed poles.
The input consists of two lists of unordered edges on 0,...,65.
Both the group formulas and the lookup of the base edges are Lean definitions.
The check below compares every mate of the developed family to a certificate.
-/
namespace Kotzig.Direct

inductive Kind
  | cyclic
  | quaternion
  deriving DecidableEq

abbrev Base := List (Nat × Nat)

/-- Q32 has a^16 = 1, b^2 = a^8, b*a*b⁻¹ = a⁻¹.
    Label x represents a^(x % 8 + 8*(x / 16)) * b^((x/8) % 2). -/
def exponent (x : Nat) : Nat := x % 8 + (x / 16) * 8
def side (x : Nat) : Nat := x / 8 % 2
def pack (u v : Nat) : Nat := u % 8 + v * 8 + (u % 16) / 8 * 16

def mul (g : Kind) (x y : Nat) : Nat :=
  match g with
  | .cyclic => (x + y) % 32
  | .quaternion =>
    let u := if side x = 0 then exponent x + exponent y
             else exponent x + 32 - exponent y + 8 * side y
    pack u ((side x + side y) % 2)

def inv (g : Kind) (x : Nat) : Nat :=
  match g with
  | .cyclic => (32 - x) % 32
  | .quaternion =>
    if side x = 0 then pack (16 - exponent x) 0 else pack (exponent x + 8) 1

/-- Simultaneous left multiplication on the two copies, fixing 64 and 65. -/
def left (g : Kind) (t x : Nat) : Nat :=
  if x < 64 then 32 * (x / 32) + mul g t (x % 32) else x

/-- Base matching conjugated by the point action of t. The sentinel 66
    for a missing endpoint stays outside the vertex set under left. -/
def translate (g : Kind) (b : Base) (t x : Nat) : Nat :=
  left g t (Cyclic.partner 66 (left g (inv g t) x) b)

def anchor (x : Nat) : Nat := if x < 64 then x ^^^ 16 else x ^^^ 1

def mate (g : Kind) (p q : Base) (i x : Nat) : Nat :=
  if i < 32 then translate g p i x
  else if i < 64 then translate g q (i - 32) x
  else anchor x

def develop (g : Kind) (p q : Base) : Family 66 :=
  fun i x y => mate g p q i.val x.val = y.val

def agreesAt (g : Kind) (p q : Base) (c : Certificate) (i : Nat) : Bool :=
  (List.range 66).all fun x => c.mate i x == mate g p q i x

def Agrees (g : Kind) (p q : Base) (c : Certificate) (k : Nat) : Prop :=
  ∀ i, i < k → agreesAt g p q c i = true

theorem agrees_zero (g : Kind) (p q : Base) (c : Certificate) : Agrees g p q c 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

variable {g : Kind} {p q : Base} {c : Certificate}

theorem agrees_succ {k : Nat} (prev : Agrees g p q c k)
    (row : agreesAt g p q c k = true) : Agrees g p q c (k + 1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
  · exact prev i h
  · exact h.symm ▸ row

theorem agrees_sound (h : Agrees g p q c 65) : c.family 66 = develop g p q := by
  funext i x y
  have hi := h i.val i.isLt
  have hx := List.all_eq_true.mp hi x.val (List.mem_range.mpr x.isLt)
  exact congrArg (· = y.val) (beq_iff_eq.mp hx)

/-- Check both inverse identities and range on the actual point labels.
    In particular, the compact definition really transports every base edge
    forward by left multiplication, with no assumption about a lookup table. -/
def inverseCheck (g : Kind) : Bool :=
  (List.range 32).all fun t => (List.range 66).all fun x =>
    decide (left g t x < 66) &&
    (left g (inv g t) (left g t x) == x) &&
    (left g t (left g (inv g t) x) == x)

set_option maxHeartbeats 8000000 in
theorem inverse_valid (g : Kind) : inverseCheck g = true := by
  cases g <;> decide +kernel

theorem left_inverse {t x : Nat} (ht : t < 32) (hx : x < 66) :
    left g t x < 66 ∧ left g (inv g t) (left g t x) = x ∧
      left g t (left g (inv g t) x) = x := by
  have row := List.all_eq_true.mp (inverse_valid g) t (List.mem_range.mpr ht)
  have h := List.all_eq_true.mp row x (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem translate_forward (g : Kind) (b : Base) {t x : Nat} (ht : t < 32) (hx : x < 66) :
    translate g b t (left g t x) = left g t (Cyclic.partner 66 x b) := by
  unfold translate
  rw [(left_inverse (g := g) ht hx).2.1]

end Kotzig.Direct

#print axioms Kotzig.Direct.agrees_sound
#print axioms Kotzig.Direct.inverse_valid
#print axioms Kotzig.Direct.translate_forward
