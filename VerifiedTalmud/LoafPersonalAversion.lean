import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 112a:8. Rav Huna’s personal aversion explains passing the loaf to an attendant despite a common legal standard.
MODEL: Model his and the attendant’s willingness with common permission and a personal aversion limited to the former. Hold other obstacles absent.
-/
namespace Talmud.LoafPersonalAversion
open Catalog

def test (v : Person) (b p a : Prop) := v=«rav-huna» ∧ (p ∧ (b → ¬a))

theorem criterion (p a : Prop) :
    test «rav-huna» False p a ∧ ¬test «rav-huna» True p a ↔ p ∧ a := by
  simp [test] at * <;> grind

theorem boundary (p a : Prop) :
    (test «rav-huna» True p a ↔ test «rav-huna» False p a) ↔ (a → ¬p) := by
  simp [test] at * <;> grind

end Talmud.LoafPersonalAversion
