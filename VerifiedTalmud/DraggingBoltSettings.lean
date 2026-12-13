import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 102a:4. Yehuda permits the tied dragging bolt outside the Temple and reserves the detached one for Temple use.
MODEL: Restrict to those two examples. Compare with the opening view which permits the tied example only in the Temple and excludes the detached one.
-/
namespace Talmud.DraggingBoltSettings
open Catalog

def test (v : Person) (opening temple tied : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (opening ∧ temple ∧ tied ∨ ¬opening ∧ (temple ∨ tied))

theorem criterion (p t : Prop) :
    test «rabbi-yehudah-b-ilai» False p t ∧ ¬test «rabbi-yehudah-b-ilai» True p t ↔ (p ↔ ¬t) := by
  simp [test] at * <;> grind

theorem boundary (p t : Prop) :
    (test «rabbi-yehudah-b-ilai» False p t ↔ test «rabbi-yehudah-b-ilai» True p t) ↔ (p ↔ t) := by
  simp [test] at * <;> grind

end Talmud.DraggingBoltSettings
