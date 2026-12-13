import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 36a:9-11. Rava credits the available alternative plea while Abaye objects in the face of contrary witnesses.
MODEL: Model only the force of this argument. The ability to make the alternative plea is necessary, and conclusive contrary evidence defeats it on the objection, unlike mere suspicion.
-/
namespace Talmud.RenterAlternativeCredibility
open Catalog

def test (v : Person) (p e : Prop) := p ∧ (v=«rava» ∨ v=«abaye» ∧ ¬e)

theorem criterion (p e : Prop) :
    (test «rava» p e ↔ test «abaye» p e) ↔ (p → ¬e) := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (p e : Prop) (q : test «rava» p e) :
    ¬test «abaye» p e ↔ test «abaye» p (¬e) := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.RenterAlternativeCredibility
