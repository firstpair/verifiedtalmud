import VerifiedTalmud.Catalog

namespace Talmud.LampDesignation
open Catalog
set_option autoImplicit false

/-! Separate potential use, designation and actual use. -/
inductive Reading where | ordinary | explicit

def reporter : Reading → Option Person
  | .ordinary => some «rabbi-yirmeyah»
  | .explicit => none

def barred (r : Reading) (typical chosen : Prop) :=
  chosen ∨ (r = .ordinary ∧ typical)

theorem dispute (t c : Prop) :
    barred .ordinary t c ∧ ¬ barred .explicit t c ↔ t ∧ ¬ c := by
  simp [barred]
  grind

theorem attribution (r : Reading) :
    barred r True False ↔ reporter r = some «rabbi-yirmeyah» := by
  cases r <;> simp [barred,reporter]

theorem no_conflict (r : Reading) (t : Prop) :
    barred r t True := Or.inl trivial

inductive Lamp where | fresh | old | out | burning
  deriving DecidableEq
def movable (p : Person) (l : Lamp) :=
  (p = «rabbi-yehudah-b-ilai» ∧ l = .fresh) ∨
  (p = «rabbi-meir» ∧ (l = .fresh ∨ l = .old)) ∨
  (p = «shimon-bar-yochai» ∧ l ≠ .burning)

instance (p : Person) (l : Lamp) : Decidable (movable p l) := by unfold movable; infer_instance

theorem chain (l : Lamp) :
    (movable «rabbi-yehudah-b-ilai» l → movable «rabbi-meir» l) ∧
    (movable «rabbi-meir» l → movable «shimon-bar-yochai» l) := by
  cases l <;> decide

theorem after_use (l : Lamp) :
    movable «shimon-bar-yochai» l ∧ ¬movable «rabbi-meir» l ↔ l = .out := by
  cases l <;> decide

theorem lost_history :
    ¬ ∃ f : Prop → Prop, ∀ l, f (l = Lamp.burning) ↔ movable «rabbi-meir» l := by
  rintro ⟨f,h⟩
  have x := h .out
  have y := h .old
  simp at x y
  exact (by decide : ¬movable «rabbi-meir» .out)
    (x.mp (y.mpr (by decide)))

end Talmud.LampDesignation
