import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 98a:6-9. Rav requires a prior teaching in a personally relevant case. The Gemara gives two alternative grounds for crediting this report.
MODEL: Compare the proposed answers separately. Treat reference to the family precedent and the additional teaching as alternative exceptions here alone.
-/
namespace Talmud.PriorTeaching
open Catalog

def test (v : Person) (prior exception : Prop) := v=«rav» ∧ (prior ∨ exception)

theorem robust (p f t : Prop) :
    test «rav» p f ∧ test «rav» p t ↔ p ∨ (f ∧ t) := by
  simp [test] at * <;> grind

theorem inference (p f t : Prop) :
    test «rav» p f ∧ ¬test «rav» p t ↔ ¬p ∧ f ∧ ¬t := by
  simp [test] at * <;> grind

end Talmud.PriorTeaching
