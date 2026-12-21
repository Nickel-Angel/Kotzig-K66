import Multiplier

/-!
No nontrivial automorphism of a perfect one-factorization of K₆₆ has
eleventh power equal to the identity. No cyclic or starter assumption
is made. Only one-directional preservation of incidence is needed.

There are at least ten fixed colours. At a moved vertex the mates in
different fixed colours have disjoint eleven-point orbits, so there can
be at most six such colours.
-/

namespace Kotzig.NoEleven
open Multiplier

section Orbit
variable {α : Type} {g : α → α}

def power (g : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => g (power g k x)

def Period (g : α → α) : Prop := ∀ x, power g 11 x = x

theorem power_add (g : α → α) (a b : Nat) (x : α) :
    power g (a + b) x = power g a (power g b x) := by
  induction a with
  | zero => simp [power]
  | succ a ih => rw [Nat.succ_add, power, ih, power]

theorem power_mul {x : α} {a : Nat} (h : power g a x = x) (b : Nat) :
    power g (a * b) x = x := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, power_add, h, ih]

theorem power_mod (h : Period g) (k : Nat) (x : α) :
    power g k x = power g (k % 11) x := by
  calc
    _ = power g (k % 11 + 11 * (k / 11)) x := by rw [Nat.mod_add_div]
    _ = _ := by rw [power_add, power_mul (h x)]

/-- Only this fixed eleven-element arithmetic fact uses closed computation. -/
theorem nonzero_inverse : ∀ a : Fin 11, a.val ≠ 0 →
    ∃ b : Fin 11, (a.val * b.val) % 11 = 1 := by decide +kernel

theorem short_fixed (h : Period g) {k : Nat} (hk : 0 < k) (hk' : k < 11)
    {x : α} (he : power g k x = x) : g x = x := by
  obtain ⟨b, hb⟩ := nonzero_inverse ⟨k, hk'⟩ (Nat.ne_of_gt hk)
  change (k * b.val) % 11 = 1 at hb
  have hh := power_mul he b.val
  rw [power_mod h, hb] at hh
  exact hh

theorem power_distinct (h : Period g) {x : α} (move : g x ≠ x)
    {a b : Nat} (lt : a < b) (bound : b < 11) : power g a x ≠ power g b x := by
  intro he
  apply move
  apply short_fixed h (k := b - a) (by omega) (by omega)
  calc
    _ = power g (b - a) (power g 11 x) := by rw [h x]
    _ = power g ((11 - a) + b) x := by
      rw [← power_add, show b - a + 11 = (11 - a) + b by omega]
    _ = x := by
      rw [power_add, ← he, ← power_add, show 11 - a + a = 11 by omega, h x]

def orbit (g : α → α) (x : α) : List α :=
  (List.finRange 11).map (fun i => power g i.val x)

theorem orbit_length (g : α → α) (x : α) : (orbit g x).length = 11 := by
  rw [orbit, List.length_map, List.length_finRange]

theorem orbit_nodup (h : Period g) {x : α} (move : g x ≠ x) : (orbit g x).Nodup := by
  unfold orbit List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (List.nodup_finRange 11)
  intro i j ne
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | lt
  · exact power_distinct h move lt j.isLt
  · exact (ne (Fin.ext eq)).elim
  · exact Ne.symm (power_distinct h move lt i.isLt)

theorem power_mem (h : Period g) (x : α) (k : Nat) : power g k x ∈ orbit g x := by
  let i : Fin 11 := ⟨k % 11, Nat.mod_lt k (by decide)⟩
  exact List.mem_map.mpr ⟨i, List.mem_finRange _, (power_mod h k x).symm⟩

theorem self_mem (h : Period g) (x : α) : x ∈ orbit g x := power_mem h x 0

theorem orbit_symm (h : Period g) {x y : α} (hy : y ∈ orbit g x) : x ∈ orbit g y := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  have hmem := power_mem h (power g i.val x) (11 - i.val)
  rw [← power_add, show 11 - i.val + i.val = 11 by omega, h x] at hmem
  exact hmem

theorem orbit_trans (h : Period g) {x y z : α} (hy : y ∈ orbit g x)
    (hz : z ∈ orbit g y) : z ∈ orbit g x := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
  rw [← power_add]
  exact power_mem h x _

theorem partition_length (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !(p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : p x <;> simp only [List.filter_cons, hx, Bool.false_eq_true, ite_false,
      ite_true, Bool.not_true, Bool.not_false, List.length_cons] <;> omega

theorem in_closed_list {l : List α} (closed : ∀ x ∈ l, g x ∈ l)
    {x : α} (hx : x ∈ l) : orbit g x ⊆ l := by
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  have reaches (k : Nat) : power g k x ∈ l := by
    induction k with
    | zero => exact hx
    | succ k ih => exact closed _ ih
  exact reaches i.val

/-- Strip one full orbit from a closed list of moved points. -/
theorem moved_multiple [DecidableEq α] (h : Period g) (l : List α) (nodup : l.Nodup)
    (moves : ∀ x ∈ l, g x ≠ x) (closed : ∀ x ∈ l, g x ∈ l) :
    l.length % 11 = 0 := by
  induction hl : l.length using Nat.strongRecOn generalizing l with
  | ind k ih =>
    cases l with
    | nil => rw [← hl]; rfl
    | cons x t =>
      let xs := x :: t
      let keep (y : α) := decide (y ∈ orbit g x)
      let rest := xs.filter fun y => !(keep y)
      have part : (xs.filter keep).length + rest.length = xs.length :=
        partition_length xs keep
      have mem : x ∈ xs := List.mem_cons_self
      have sub : orbit g x ⊆ xs := in_closed_list closed mem
      have eq : (xs.filter keep).Perm (orbit g x) := by
        refine (List.perm_ext_iff_of_nodup (nodup.sublist List.filter_sublist)
          (orbit_nodup h (moves x mem))).mpr ?_
        intro y
        simp only [List.mem_filter, keep, decide_eq_true_eq]
        exact ⟨And.right, fun hy => ⟨sub hy, hy⟩⟩
      rw [eq.length_eq, orbit_length] at part
      change xs.length = k at hl
      have small : rest.length < k := by omega
      have memRest (y : α) : y ∈ rest ↔ y ∈ xs ∧ y ∉ orbit g x := by
        simp [rest, keep]
      have rmoves (y : α) (hy : y ∈ rest) := moves y ((memRest y).mp hy).1
      have rclosed (y : α) (hy : y ∈ rest) : g y ∈ rest := by
        obtain ⟨hy', hout⟩ := (memRest y).mp hy
        apply (memRest _).mpr
        refine ⟨closed _ hy', fun hin => hout ?_⟩
        exact orbit_trans h hin (orbit_symm h (power_mem h y 1))
      have rem := ih rest.length small rest (nodup.sublist List.filter_sublist) rmoves rclosed rfl
      omega

end Orbit

def fixedColours (f : I → I) : List I := (List.finRange 65).filter fun i => f i == i

theorem ten_fixed {f : I → I} (h : Period f) : 10 ≤ (fixedColours f).length := by
  let all := List.finRange 65
  let moved := all.filter fun i => !(f i == i)
  have mem (i : I) : i ∈ moved ↔ f i ≠ i := by simp [moved, all, List.mem_finRange]
  have closed (i : I) (hi : i ∈ moved) : f i ∈ moved := by
    apply (mem _).mpr
    intro e
    have eq := congrArg (power f 10) e
    change power f 10 (power f 1 (f i)) = power f 10 (power f 1 i) at eq
    rw [← power_add, ← power_add] at eq
    exact (mem i).mp hi ((h (f i)).symm.trans (eq.trans (h i)))
  have hm := moved_multiple h moved ((List.nodup_finRange 65).sublist List.filter_sublist)
    (fun i hi => (mem i).mp hi) closed
  have split : (fixedColours f).length + moved.length = 65 :=
    (partition_length all (fun i => f i == i)).trans List.length_finRange
  omega

section Incidence

variable {F : Family 66} {a : Action}

theorem preserve_power (h : Preserves F a) {i : I} {x y : V} (e : F i x y) (k : Nat) :
    F (power a.f k i) (power a.v k x) (power a.v k y) := by
  induction k with
  | zero => exact e
  | succ k ih => exact h _ _ _ ih

/-- The induced colour action automatically has eleventh power equal to
    the identity by edge ownership. This is not assumed as input. -/
theorem colour_period (f : OneFactorization F) (h : Preserves F a) (hv : Period a.v) :
    Period a.f := by
  intro i
  obtain ⟨y, hy⟩ := (f.matching i).mate 0
  have e : F i 0 y := (hy y).mpr rfl
  have ne : (0 : V) ≠ y := fun eq => (f.matching i).loopless 0 (eq.symm ▸ e)
  obtain ⟨j, hj⟩ := f.partition 0 y ne
  have e' := preserve_power h e 11
  rw [hv 0, hv y] at e'
  exact ((hj _).mp e').trans ((hj _).mp e).symm

theorem mate_orbit (f : OneFactorization F) (h : Preserves F a) (hv : Period a.v)
    {i : I} (hi : a.f i = i) {x y z t : V} (e : F i x y)
    (hz : z ∈ orbit a.v x) (et : F i z t) : t ∈ orbit a.v y := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
  have e' := preserve_power h e k.val
  have fi : power a.f k.val i = i := by
    have h' : power a.f 1 i = i := hi
    simpa only [Nat.one_mul] using power_mul h' k.val
  rw [fi] at e'
  obtain ⟨w, hw⟩ := (f.matching i).mate (power a.v k.val x)
  have eq := ((hw _).mp et).trans ((hw _).mp e').symm
  exact eq.symm ▸ power_mem hv y k.val

/-- A fixed colour sends every point of one orbit into the mate's orbit,
    and vice versa. The point u can be any representative of the latter. -/
theorem closed_two (f : OneFactorization F) (h : Preserves F a) (hv : Period a.v)
    {i : I} (hi : a.f i = i) {x y u z t : V} (e : F i x y) (hu : u ∈ orbit a.v y)
    (hz : z ∈ orbit a.v x ++ orbit a.v u) (et : F i z t) :
    t ∈ orbit a.v x ++ orbit a.v u := by
  apply List.mem_append.mpr
  rcases List.mem_append.mp hz with hz | hz
  · exact Or.inr (orbit_trans hv (orbit_symm hv hu) (mate_orbit f h hv hi e hz et))
  · exact Or.inl (mate_orbit f h hv hi ((f.matching i).symm e) (orbit_trans hv hu hz) et)

/-- If two fixed colours have overlapping mate orbits, their union
    traps a spanning walk in the union of two lists of length eleven. -/
theorem mates_disjoint (p : P1F F) (h : Preserves F a) (hv : Period a.v)
    {i j : I} (hi : a.f i = i) (hj : a.f j = j) (ne : i ≠ j)
    {x y z u : V} (e : F i x y) (e' : F j x z)
    (hy : u ∈ orbit a.v y) (hz : u ∈ orbit a.v z) : False := by
  have sub : List.finRange 66 ⊆ orbit a.v x ++ orbit a.v u := by
    intro w _
    have path := (p.perfect i j ne).connected x w
    induction path with
    | refl => exact List.mem_append.mpr (Or.inl (self_mem hv x))
    | step _ edge ih =>
      rcases edge with edge | edge
      · exact closed_two p.toOneFactorization h hv hi e hy (ih (List.mem_finRange _)) edge
      · exact closed_two p.toOneFactorization h hv hj e' hz (ih (List.mem_finRange _)) edge
  have hl := (List.nodup_finRange 66).length_le_of_subset sub
  rw [List.length_finRange, List.length_append, orbit_length, orbit_length] at hl
  omega

theorem mate_count (p : P1F F) (h : Preserves F a) (hv : Period a.v)
    {x : V} (hm : a.v x ≠ x) (mate : I → V) (e : ∀ i, F i x (mate i))
    (l : List I) (hn : l.Nodup) (fixed : ∀ i ∈ l, a.f i = i) :
    let points := l.flatMap fun i => orbit a.v (mate i)
    points.Nodup ∧ points.length = l.length * 11 := by
  induction l with
  | nil => exact ⟨List.nodup_nil, rfl⟩
  | cons i t ih =>
    obtain ⟨out, tn⟩ := List.nodup_cons.mp hn
    have hi := fixed i List.mem_cons_self
    have ft (j : I) (hj : j ∈ t) := fixed j (List.mem_cons_of_mem i hj)
    obtain ⟨td, tl⟩ := ih tn ft
    have mv : a.v (mate i) ≠ mate i := by
      intro he
      exact hm (fixed_step p.toOneFactorization h hi he ((p.matching i).symm (e i)))
    simp only [List.flatMap_cons, List.length_cons, List.length_append, orbit_length]
    constructor
    · refine List.nodup_append.mpr ⟨orbit_nodup hv mv, td, ?_⟩
      intro v hv' w hw eq
      subst w
      obtain ⟨j, hj, hw'⟩ := List.mem_flatMap.mp hw
      have ne : i ≠ j := fun eij => out (eij.symm ▸ hj)
      exact mates_disjoint p h hv hi (ft j hj) ne (e i) (e j) hv' hw'
    · omega

theorem six_fixed (p : P1F F) (h : Preserves F a) (hv : Period a.v)
    {x : V} (hm : a.v x ≠ x) : (fixedColours a.f).length ≤ 6 := by
  let mate (i : I) := Classical.choose ((p.matching i).mate x)
  have e (i : I) : F i x (mate i) := (Classical.choose_spec ((p.matching i).mate x) _).mpr rfl
  have hn : (fixedColours a.f).Nodup := (List.nodup_finRange 65).sublist List.filter_sublist
  have fixed (i : I) (hi : i ∈ fixedColours a.f) := beq_iff_eq.mp (List.mem_filter.mp hi).2
  obtain ⟨nodup, len⟩ := mate_count p h hv hm mate e _ hn fixed
  have hl := nodup.length_le_of_subset (l₂ := List.finRange 66) (fun {_} _ => List.mem_finRange _)
  rw [List.length_finRange] at hl
  omega

/-- Main incidence statement. The maps on vertices and colours need not
    be assumed injective, surjective or of minimal order eleven. -/
theorem trivial_on_vertices (p : P1F F) (h : Preserves F a) (hv : Period a.v) : a.v = id := by
  funext x
  change a.v x = x
  apply Classical.byContradiction
  intro moved
  have upper := six_fixed p h hv moved
  have lower := ten_fixed (colour_period p.toOneFactorization h hv)
  omega

/-- Standard vertex formulation. The vertex permutation carries every
    matching to a matching in the same family. -/
def Automorphism (F : Family 66) (g : V → V) : Prop :=
  ((∀ x y, g x = g y → x = y) ∧ (∀ y, ∃ x, g x = y)) ∧
  ∀ i : I, ∃ j : I, ∀ x y : V, F i x y ↔ F j (g x) (g y)

/-- Eleven is prime, so the eleventh power and nonidentity suffice. -/
def OrderEleven (g : V → V) : Prop := Period g ∧ g ≠ id

theorem no_order_eleven (p : P1F F) : ¬ ∃ g, Automorphism F g ∧ OrderEleven g := by
  rintro ⟨g, ⟨_, ha⟩, hv, ne⟩
  let a : Action := ⟨g, fun i => Classical.choose (ha i)⟩
  have h : Preserves F a := fun i x y e => (Classical.choose_spec (ha i) x y).mp e
  exact ne (trivial_on_vertices p h hv)

theorem power_of_power (g : V → V) (k n : Nat) (x : V) :
    power (power g k) n x = power g (n * k) x := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power, ih, Nat.succ_mul, Nat.add_comm (n * k), power_add]

/-- In particular, any exponent giving the identity can have a factor
    eleven removed. This does not require a theorem on orders of groups. -/
theorem cancel_eleven (p : P1F F) {g : V → V} (hg : Automorphism F g)
    (k : Nat) (hk : ∀ x, power g (11 * k) x = x) : power g k = id := by
  let a : Action := ⟨g, fun i => Classical.choose (hg.2 i)⟩
  let b : Action := ⟨power g k, power a.f k⟩
  have h : Preserves F a := fun i x y e => (Classical.choose_spec (hg.2 i) x y).mp e
  have hb : Preserves F b := fun _ _ _ e => preserve_power h e k
  apply trivial_on_vertices p hb
  intro x
  exact (power_of_power g k 11 x).trans (hk x)

def ExactOrder (g : V → V) (m : Nat) : Prop :=
  0 < m ∧ (∀ x, power g m x = x) ∧ ∀ k, 0 < k → k < m → power g k ≠ id

theorem no_multiple_eleven (p : P1F F) :
    ¬ ∃ g k, Automorphism F g ∧ ExactOrder g (11 * k) := by
  rintro ⟨g, k, hg, pos, period, least⟩
  exact least k (by omega) (by omega) (cancel_eleven p hg k period)

end Incidence
end Kotzig.NoEleven

#print axioms Kotzig.NoEleven.ten_fixed
#print axioms Kotzig.NoEleven.colour_period
#print axioms Kotzig.NoEleven.mates_disjoint
#print axioms Kotzig.NoEleven.six_fixed
#print axioms Kotzig.NoEleven.trivial_on_vertices
#print axioms Kotzig.NoEleven.no_order_eleven
#print axioms Kotzig.NoEleven.cancel_eleven
#print axioms Kotzig.NoEleven.no_multiple_eleven
