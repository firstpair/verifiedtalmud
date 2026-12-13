import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 11b:9. Abaye’s inference is defended by assigning atonement to the High Priest’s death rather than prior exile.
MODEL: Compare two proposed explanations after judgment. One requires earlier exile as well and the other does not.
-/
namespace Talmud.ExileAtonementTrigger
open Catalog

def test (v : Person) (g e d : Prop) := v=«abaye» ∧ (d ∧ (g → e))

theorem criterion (e d : Prop) :
    test «abaye» False e d ∧ ¬test «abaye» True e d ↔ d ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (g d : Prop) :
    test «abaye» g True d ∧ test «abaye» g False d ↔ d ∧ ¬g := by
  simp [test] at * <;> grind

end Talmud.ExileAtonementTrigger
