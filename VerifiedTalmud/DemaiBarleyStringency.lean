import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:3:6. Pinhas ben Yair distinguishes an exemption for feeding animals from the stringency illustrated by his donkey.
MODEL: Compare ordinarily prepared barley with the extra demai separation in the narrative, not a universal animal response.
-/
namespace Talmud.DemaiBarleyStringency
open Catalog

def test (v : Person) (p d : Prop) := v=«rabbi-pinchas-b-yair» ∧ (p ∧ d)

theorem criterion (p d : Prop) :
    p ∧ ¬test «rabbi-pinchas-b-yair» p d ↔ p ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (p d q : Prop) :
    test «rabbi-pinchas-b-yair» p (d ∨ q) ↔ test «rabbi-pinchas-b-yair» p d ∨ test «rabbi-pinchas-b-yair» p q := by
  simp [test] at * <;> grind

end Talmud.DemaiBarleyStringency
