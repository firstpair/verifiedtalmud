import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 29b:17-21. Abaye distinguishes two cases of payment and priestly liability where Rava cross-applies the prohibitions.
MODEL: In the initial contrast only, j selects the Israelite case. Record prohibition of the payment for sacrifice and priestly liability, respectively. Later qualifications are separate.
-/
namespace Talmud.PaymentAndPriestlyRule
open Catalog

def test (v : Person) (j p l : Prop) := (v=«abaye» ∧ (p ↔ ¬j) ∧ (l ↔ j)) ∨ (v=«rava» ∧ p ∧ l)

theorem criterion (j p l : Prop) (q : test «abaye» j p l) :
    ¬test «rava» j p l ∧ (p ↔ ¬l) := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (j p l : Prop) (q : test «abaye» j p l) :
    (test «rava» j True l ↔ j) ∧ (test «rava» j p True ↔ ¬j) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.PaymentAndPriestlyRule
