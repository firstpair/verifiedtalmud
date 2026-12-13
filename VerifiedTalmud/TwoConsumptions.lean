import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 28b:10-11. Rava reads the doubled wording to include human consumption and consumption by the altar.
MODEL: Test coverage of the two classes only, not complete liability.
-/
namespace Talmud.TwoConsumptions
open Catalog

def test (v : Person) (human altar : Prop) := v=«rava» ∧ (human ∨ altar)

theorem extra (h a : Prop) :
    (test «rava» h a ∧ ¬h) ↔ ¬h ∧ a := by
  simp [test] at * <;> grind

theorem residual (h a : Prop) :
    (test «rava» h False ∧ test «rava» False a) ↔ h ∧ a := by
  simp [test] at * <;> grind

end Talmud.TwoConsumptions
