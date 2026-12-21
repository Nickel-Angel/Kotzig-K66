import Cyclic

/-!
A finite K_66 obstruction for multipliers. The argument needs only incidence
preservation. It does not assume that every automorphism comes from a unit.
-/

namespace Kotzig.Multiplier

abbrev V := Fin 66
abbrev I := Fin 65

structure Action where
  v : V → V
  f : I → I

variable {F : Family 66} {a b : Action}

def Preserves (F : Family 66) (a : Action) : Prop :=
  ∀ i x y, F i x y → F (a.f i) (a.v x) (a.v y)

def compose (a b : Action) : Action := ⟨a.v ∘ b.v, a.f ∘ b.f⟩

theorem Preserves.comp (ha : Preserves F a) (hb : Preserves F b) :
    Preserves F (compose a b) := fun i x y e => ha _ _ _ (hb i x y e)

def shift (s : Nat) : Action :=
  ⟨fun x => if x.val = 65 then x else ⟨(x.val + s) % 65, by omega⟩,
   fun i => ⟨(i.val + s) % 65, by omega⟩⟩

def mult (u : I) : Action :=
  ⟨fun x => if x.val = 65 then x else ⟨(x.val * u.val) % 65, by omega⟩,
   fun i => ⟨(i.val * u.val) % 65, by omega⟩⟩

/-- Compare the unique neighbours in a fixed factor at a fixed vertex. -/
theorem fixed_step (p : OneFactorization F) (h : Preserves F a) {i : I} (hi : a.f i = i)
    {x y : V} (hx : a.v x = x) (e : F i x y) : a.v y = y := by
  have e' := h i x y e
  rw [hi, hx] at e'
  obtain ⟨z, hz⟩ := (p.matching i).mate x
  exact ((hz _).mp e').trans ((hz _).mp e).symm

theorem fixed_all (p : OneFactorization F) (h : Preserves F a) {i j : I}
    (hc : HamiltonCycle (union (F i) (F j)))
    (hi : a.f i = i) (hj : a.f j = j) {x : V} (hx : a.v x = x) (y : V) :
    a.v y = y := by
  have path := hc.connected x y
  induction path with
  | refl => exact hx
  | step _ e ih =>
    rcases e with e | e
    · exact fixed_step p h hi ih e
    · exact fixed_step p h hj ih e

def BadFixed (a : Action) : Prop :=
  a.v 65 = 65 ∧ a.f 0 = 0 ∧ (a.f 5 = 5 ∨ a.f 13 = 13) ∧ a.v 1 ≠ 1

instance (a : Action) : Decidable (BadFixed a) := by unfold BadFixed; infer_instance

theorem noBadFixed (p : P1F F) (h : Preserves F a) : ¬ BadFixed a := by
  rintro ⟨hx, hi, hj | hj, hn⟩
  · exact hn (fixed_all p.toOneFactorization h (p.perfect 0 5 (by decide)) hi hj hx 1)
  · exact hn (fixed_all p.toOneFactorization h (p.perfect 0 13 (by decide)) hi hj hx 1)

def square (a : Action) : Action := compose a a

def IsNeg (a : Action) : Prop :=
  (∀ x, a.v x = (mult 64).v x) ∧ (∀ i, a.f i = (mult 64).f i)

instance (a : Action) : Decidable (IsNeg a) := by unfold IsNeg; infer_instance

theorem classify : ∀ u : I, u.val % 5 ≠ 0 → u.val % 13 ≠ 0 → u ≠ 1 →
    BadFixed (mult u) ∨ BadFixed (square (mult u)) ∨
    BadFixed (square (square (mult u))) ∨ IsNeg (mult u) ∨ IsNeg (square (mult u)) := by
  decide +kernel

/-- This reflection preserves the unordered pair and moves both colours 0 and 5
    whenever the pair crosses the cut of multiples of five (including infinity). -/
def flipOn (x y : V) : Action :=
  compose (shift (if x.val = 65 then 2 * y.val else x.val + y.val)) (mult 64)

theorem flip_spec : ∀ x y : V, x.val % 5 = 0 → y.val % 5 ≠ 0 →
    let t := flipOn x y
    ((t.v x = x ∧ t.v y = y) ∨ (t.v x = y ∧ t.v y = x)) ∧
    t.f 0 ≠ 0 ∧ t.f 5 ≠ 5 := by
  decide +kernel

def Translations (F : Family 66) : Prop := ∀ k, Preserves F (shift k)

theorem block (p : P1F F) (tr : Translations F) (h : Preserves F (mult 64))
    {x y : V} (hx : x.val % 5 = 0) {i : I} (hi : i = 0 ∨ i = 5)
    (e : F i x y) : y.val % 5 = 0 := by
  apply Classical.byContradiction
  intro hy
  obtain ⟨sw, h0, h5⟩ := flip_spec x y hx hy
  have hs : Preserves F (flipOn x y) := (tr _).comp h
  have e' := hs i x y e
  have ne : x ≠ y := fun eq => hy (eq ▸ hx)
  obtain ⟨j, hj⟩ := p.partition x y ne
  have e'' : F ((flipOn x y).f i) x y := by
    rcases sw with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b] at e'
      exact e'
    · rw [a, b] at e'
      exact (p.matching _).symm e'
  have eq := ((hj _).mp e'').trans ((hj i).mp e).symm
  rcases hi with rfl | rfl
  · exact h0 eq
  · exact h5 eq

theorem noNeg (p : P1F F) (tr : Translations F) (h : Preserves F a) : ¬ IsNeg a := by
  intro hn
  have hn' : Preserves F (mult 64) := by
    intro i x y e
    have e' := h i x y e
    rw [hn.1 x, hn.1 y, hn.2 i] at e'
    exact e'
  have closed : ∀ y : V, Reach (union (F 0) (F 5)) 0 y → y.val % 5 = 0 := by
    intro y path
    induction path with
    | refl => rfl
    | step _ e ih =>
      rcases e with e | e
      · exact block p tr hn' ih (Or.inl rfl) e
      · exact block p tr hn' ih (Or.inr rfl) e
  exact (by decide : (1 : V).val % 5 ≠ 0) (closed 1 ((p.perfect 0 5 (by decide)).connected 0 1))

theorem trivial (p : P1F F) (tr : Translations F) (u : I)
    (h5 : u.val % 5 ≠ 0) (h13 : u.val % 13 ≠ 0) (h : Preserves F (mult u)) :
    u = 1 := by
  apply Classical.byContradiction
  intro ne
  have h2 : Preserves F (square (mult u)) := h.comp h
  rcases classify u h5 h13 ne with h' | h' | h' | h' | h'
  · exact noBadFixed p h h'
  · exact noBadFixed p h2 h'
  · exact noBadFixed p (h2.comp h2) h'
  · exact noNeg p tr h h'
  · exact noNeg p tr h2 h'

theorem translated (s : Cyclic.Starter) : Translations (Cyclic.develop 66 s) := by
  intro k i x y h
  change Cyclic.mate s 65 i.val x.val = y.val at h
  change Cyclic.mate s 65 ((shift k).f i).val ((shift k).v x).val = ((shift k).v y).val
  simp only [shift, Cyclic.mate] at h ⊢
  by_cases inf : x.val = 65
  · simp only [inf, ite_true] at h ⊢
    rw [ite_eq_right (show y.val ≠ 65 by omega), h]
  · have sx : (x.val + k) % 65 ≠ 65 := by omega
    simp only [inf, ite_false, sx] at h ⊢
    by_cases pivot : x.val = i.val
    · simp only [pivot, ite_true] at h ⊢
      rw [ite_eq_left (show y.val = 65 by omega)]
      exact h
    · have notPivot : (x.val + k) % 65 ≠ (i.val + k) % 65 := by omega
      simp only [pivot, ite_false, notPivot] at h ⊢
      have same : ((x.val + k) % 65 + 65 - (i.val + k) % 65) % 65 =
          (x.val + 65 - i.val) % 65 := by omega
      rw [same]
      split at h
      · next hy =>
        rw [ite_eq_left hy, ite_eq_right (show y.val ≠ 65 by omega)]
        dsimp
        omega
      · next hy =>
        rw [ite_eq_right hy, ite_eq_left (show y.val = 65 by omega)]
        exact h

/-- Preservation of the normalized base factor alone suffices. -/
def FixesBase (F : Family 66) (u : I) : Prop :=
  ∀ x y, F 0 x y → F 0 ((mult u).v x) ((mult u).v y)

theorem conjugate (i u : I) (x : V) :
    (shift (i.val * u.val)).v ((mult u).v ((shift (65 - i.val)).v x)) = (mult u).v x := by
  by_cases inf : x.val = 65
  · simp [shift, mult, inf]
  · have hx : (x.val + (65 - i.val)) % 65 ≠ 65 := by omega
    have hx' : (x.val + (65 - i.val)) % 65 * u.val % 65 ≠ 65 := by omega
    apply Fin.ext
    simp only [shift, mult, inf, ite_false, hx, hx']
    rw [Nat.mod_mul_mod, Nat.mod_add_mod, ← Nat.add_mul, Nat.add_assoc,
        Nat.sub_add_cancel (show i.val ≤ 65 by omega), Nat.add_mul, Nat.add_mul_mod_self_left]

theorem preserves_of_base (tr : Translations F) {u : I} (h : FixesBase F u) :
    Preserves F (mult u) := by
  intro i x y e
  have e0 := tr (65 - i.val) i x y e
  have hi : (shift (65 - i.val)).f i = 0 := by
    apply Fin.ext
    change (i.val + (65 - i.val)) % 65 = 0
    omega
  rw [hi] at e0
  have e' := tr (i.val * u.val) 0 _ _ (h _ _ e0)
  rw [conjugate, conjugate] at e'
  have hi' : (shift (i.val * u.val)).f 0 = (mult u).f i := by
    apply Fin.ext
    change (0 + i.val * u.val) % 65 = (i.val * u.val) % 65
    rw [Nat.zero_add]
  rw [hi'] at e'
  exact e'

theorem starter_multiplier {s : Cyclic.Starter} (p : P1F (Cyclic.develop 66 s))
    (u : I) (h5 : u.val % 5 ≠ 0) (h13 : u.val % 13 ≠ 0)
    (h : FixesBase (Cyclic.develop 66 s) u) : u = 1 :=
  trivial p (translated s) u h5 h13 (preserves_of_base (translated s) h)

end Kotzig.Multiplier

#print axioms Kotzig.Multiplier.trivial
#print axioms Kotzig.Multiplier.starter_multiplier
