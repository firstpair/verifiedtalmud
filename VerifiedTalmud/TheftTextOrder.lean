import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 64a:7-10. Rava supplies the closing generalization to distinguish an analogy from simple general-detail or detail-general readings.
MODEL: Model that structural requirement with the particular fixed. Do not assume which analogues qualify.
-/
namespace Talmud.TheftTextOrder
open Catalog

def test (v : Person) (opening closing : Prop) := v=«rava» ∧ opening ∧ closing

theorem complete (a b : Prop) :
    (test «rava» a True ∧ ¬test «rava» a b) ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

theorem short (a b : Prop) :
    (¬test «rava» a b ∧ (test «rava» True b ∨ test «rava» a True)) ↔ ¬(a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.TheftTextOrder
