import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 5:6:4. Rav describes what Rabbi Hiyya would concede about the order of payment and acquisition.
MODEL: Compare the three timing patterns in the specified market case. Collapse each event to now or later with at least one occurring now. Do not extend to two deferred events.
-/
namespace Talmud.PaymentOrderContrast
open Catalog

def test (v w : Person) (p a : Prop) := v=«rav» ∧ w=«rabbi-chiyya» ∧ ((p ∨ a) ∧ ¬(a ∧ ¬p))

theorem criterion (p a : Prop) :
    (test «rav» «rabbi-chiyya» p a ∧ ¬test «rav» «rabbi-chiyya» a p) ↔ p ∧ ¬a := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

theorem boundary (p a : Prop) (h : p ∨ a) :
    (test «rav» «rabbi-chiyya» p a ∧ test «rav» «rabbi-chiyya» a p) ↔ p ∧ a := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

end Talmud.PaymentOrderContrast
