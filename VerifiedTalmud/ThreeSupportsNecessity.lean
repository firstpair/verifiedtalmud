import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:2:15. Shimon the Just gives three supports alongside a claim about sacrifices.
MODEL: Read each as necessary, identifying the sacrificial service with worship for this comparison. Test consistency without claiming sufficiency.
-/
namespace Talmud.ThreeSupportsNecessity
open Catalog

def test (v : Person) (stands study worship kindness : Prop) := v=«shimon-hatzaddik» ∧ (stands → study ∧ worship ∧ kindness)

theorem criterion (s t k : Prop) :
    test «shimon-hatzaddik» s t False k ↔ ¬s := by
  simp [test] at * <;> grind

theorem boundary (t w k : Prop) :
    test «shimon-hatzaddik» True t w k ↔ (t ∧ k) ∧ w := by
  simp [test] at * <;> grind

end Talmud.ThreeSupportsNecessity
