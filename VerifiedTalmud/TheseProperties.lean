import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 5:3:3. The joint report treats these properties as extending beyond death. The patronymic ben Ḥanina is bracketed in the witness.
MODEL: Conditional on that supplied identification. Compare the explicit designation to a personal lifetime restriction only.
-/
namespace Talmud.TheseProperties
open Catalog

def test (v : Person) (these alive : Prop) := v=«rabbi-yose-b-chanina» ∧ (these ∨ alive)

theorem difference (t a : Prop) :
    (test «rabbi-yose-b-chanina» t a ∧ ¬a) ↔ t ∧ ¬a := by
  simp [test] at * <;> grind

theorem survival (t : Prop) :
    (test «rabbi-yose-b-chanina» t True ∧ test «rabbi-yose-b-chanina» t False) ↔ t := by
  simp [test] at * <;> grind

end Talmud.TheseProperties
