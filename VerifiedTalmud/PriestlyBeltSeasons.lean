import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 12b:6. Ravin confines the dispute about the belt material to ordinary priests.
MODEL: Test linen as against a mixed belt by priestly office and day under the two named positions.
-/
namespace Talmud.PriestlyBeltSeasons
open Catalog

def test (v : Person) (h d : Prop) := h ∧ d ∨ ¬h ∧ v=«rabbi-elazar-b-shimon»

theorem criterion (h d : Prop) :
    test «rabbi-elazar-b-shimon» h d ∧ ¬test «rabi» h d ↔ ¬h := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (h d : Prop) :
    (¬(test «rabi» h d ↔ test «rabi» h (¬d)) ∧ ¬(test «rabbi-elazar-b-shimon» h d ↔ test «rabbi-elazar-b-shimon» h (¬d))) ↔ h := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.PriestlyBeltSeasons
