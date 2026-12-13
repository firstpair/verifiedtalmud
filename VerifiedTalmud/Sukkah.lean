import VerifiedTalmud.Catalog

/-!
# Mishnah Sukkah 1:1, the opening structural tests

SOURCE: https://www.sefaria.org/Mishnah_Sukkah.1.1 and Bavli Sukkah 2a.
DISPUTE: Rabbi Yehuda permits heights above twenty cubits. Both rules
retain the lower bound, wall count and shade test in this model.
MODELING: We check only these tests. The later dispute about an old sukkah,
roof materials, exemptions and qualifications of the height rule are outside
this fragment. The wall count presupposes that someone has assessed which
partitions count, including partial ones (Bavli Sukkah 6b–7a).
-/

namespace Talmud.Sukkah

/-- MODELING: choose any common scale fine enough to express the measurements.
An example is one tick per handbreadth and six ticks per cubit. -/
structure Scale where
  handbreadth : Nat
  cubit : Nat
  positive : 0 < handbreadth
  ordered : handbreadth ≤ cubit

example : Nonempty Scale := ⟨⟨1, 6, by decide, by decide⟩⟩

/-- SOURCE: Bavli Sukkah 22b:6–7 distinguishes the floor from the roof.
MODELING: measure a nonempty floor in equal units, each sunny or shaded. -/
structure Floor where
  area : Nat
  sun : Nat
  positive : 0 < area
  bounded : sun ≤ area

def shade (f : Floor) : Nat := f.area - f.sun

structure Booth where
  height : Nat
  walls : Nat
  floor : Floor

inductive Rule
  | capped | uncapped
  deriving DecidableEq, Repr

def speaker : Rule → Option Person
  | .capped => none
  | .uncapped => some Catalog.«rabbi-yehudah-b-ilai»

def passes (s : Scale) (r : Rule) (b : Booth) : Prop :=
  10 * s.handbreadth ≤ b.height ∧
  3 ≤ b.walls ∧
  b.floor.sun ≤ shade b.floor ∧
  (r = .uncapped ∨ b.height ≤ 20 * s.cubit)

/-- A floor with an odd number of units permits at most half rounded down. -/
theorem floor_bound (f : Floor) : f.sun ≤ shade f ↔ f.sun ≤ f.area / 2 := by
  unfold shade
  omega

theorem capped_implies_yehuda (s : Scale) (b : Booth) (r : Rule)
    (hr : speaker r = some Person.yehuda) (ok : passes s .capped b) :
    passes s r b := by
  cases r
  · contradiction
  · exact ⟨ok.1, ok.2.1, ok.2.2.1, Or.inl rfl⟩

/-- The upper limit makes a difference only after the other tests pass. -/
theorem disagreement_iff (s : Scale) (b : Booth) :
    (passes s .uncapped b ∧ ¬ passes s .capped b) ↔
    20 * s.cubit < b.height ∧ 3 ≤ b.walls ∧ b.floor.sun ≤ shade b.floor := by
  have := s.ordered
  simp [passes]
  omega

/-- A fixed floor plan can meet either height rule by changing only height
if and only if both of the non-height requirements are already met. -/
theorem height_change_iff (s : Scale) (b : Booth) :
    (∃ h, ∀ r, passes s r { b with height := h }) ↔
    3 ≤ b.walls ∧ b.floor.sun ≤ shade b.floor := by
  constructor
  · rintro ⟨_, ok⟩
    exact ⟨(ok .capped).2.1, (ok .capped).2.2.1⟩
  · rintro ⟨hw, hf⟩
    have := s.ordered
    have fits : 10 * s.handbreadth ≤ 20 * s.cubit := by omega
    exact ⟨10 * s.handbreadth, fun _ => ⟨Nat.le_refl _, hw, hf, Or.inr fits⟩⟩

theorem more_walls_and_shade (s : Scale) (r : Rule) (a b : Booth)
    (height : b.height = a.height) (walls : a.walls ≤ b.walls)
    (area : b.floor.area = a.floor.area) (sun : b.floor.sun ≤ a.floor.sun)
    (ok : passes s r a) : passes s r b := by
  obtain ⟨lo, hw, hf, hi⟩ := ok
  rw [floor_bound] at hf
  refine ⟨height.symm ▸ lo, Nat.le_trans hw walls, (floor_bound _).mpr ?_, ?_⟩
  · rw [area]
    exact Nat.le_trans sun hf
  · rw [height]
    exact hi

/-- Three walls, with precisely half the floor in sunlight. -/
def edge (h : Nat) : Booth := ⟨h, 3, ⟨2, 1, by decide, by decide⟩⟩

theorem lower_boundary (s : Scale) (r : Rule) :
    passes s r (edge (10 * s.handbreadth)) ∧
    ¬ passes s r (edge (10 * s.handbreadth - 1)) := by
  have := s.ordered
  have fits : 10 * s.handbreadth ≤ 20 * s.cubit := by omega
  refine ⟨⟨Nat.le_refl _, Nat.le_refl 3, Nat.le_refl 1, Or.inr fits⟩, ?_⟩
  intro h
  have lo := h.1
  simp only [edge] at lo
  have := s.positive
  omega

theorem upper_boundary (s : Scale) :
    passes s .capped (edge (20 * s.cubit)) ∧
    passes s .uncapped (edge (20 * s.cubit + 1)) ∧
    ¬ passes s .capped (edge (20 * s.cubit + 1)) := by
  have := s.ordered
  refine ⟨⟨?_, Nat.le_refl 3, Nat.le_refl 1, Or.inr (Nat.le_refl _)⟩,
    (disagreement_iff s _).mpr ⟨Nat.lt_succ_self _, Nat.le_refl 3, Nat.le_refl 1⟩⟩
  simp only [edge]
  omega

end Talmud.Sukkah
