import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 5:8:2. The two regional schools differ on the scope of the position attributed to Rabbi Nehemiah.
MODEL: Compare the broader and narrower readings for an act following one of two mutually exclusive preliminaries. Keep the schools separate from the tanna.
-/
namespace Talmud.SequenceAfterMaamar
open Catalog

def test (v : Person) (m g x : Prop) := v=«rabbi-nehemiyah» ∧ ((m ∧ ¬g) ∨ (g ∧ ¬m ∧ x))

theorem criterion (m g : Prop) :
    test «rabbi-nehemiyah» m g True ∧ ¬test «rabbi-nehemiyah» m g False ↔ g ∧ ¬m := by
  simp [test] at * <;> grind

theorem boundary (m g : Prop) (h : m ↔ ¬g) :
    (test «rabbi-nehemiyah» m g False ↔ test «rabbi-nehemiyah» m g True) ↔ m := by
  simp [test] at * <;> grind

end Talmud.SequenceAfterMaamar
