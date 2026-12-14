import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 4b:13. Rav Sheshet links two cases of failure to learn what ought to have been learned.
MODEL: Isolate the shared exemption explanation, tracking obvious text and absence of the leading member as alternative triggers of a missed duty of inquiry.
-/
namespace Talmud.CourtConsultationExemption
open Catalog

def test (v : Person) (t a l : Prop) := v=«rav-sheshet» ∧ ((t ∨ a) ∧ ¬l)

theorem criterion (t a l : Prop) :
    test «rav-sheshet» t a l ∧ ¬test «rav-sheshet» t False l ↔ ¬t ∧ a ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (t a l : Prop) :
    test «rav-sheshet» t False l ∧ test «rav-sheshet» False a l ↔ t ∧ a ∧ ¬l := by
  simp [test] at * <;> grind

end Talmud.CourtConsultationExemption
