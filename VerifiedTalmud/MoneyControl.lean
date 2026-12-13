import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 66a:7-9. The Gemara tests an explanation based on Rabbi’s eligibility dispute against the parallel case of money.
MODEL: Assume two proposed barriers, age and concern for mishap. Money removes only the age barrier. No assignment of the disputed mishap positions.
-/
namespace Talmud.MoneyControl
open Catalog

def test (v : Person) (money ageFail risk : Prop) := v=«rabi» ∧ ((¬money ∧ ageFail) ∨ risk)

theorem control (a b r : Prop) :
    (test «rabi» True a r ↔ test «rabi» True b r) ∧ ((test «rabi» False a r ↔ test «rabi» False b r) ↔ (r ∨ (a ↔ b))) := by
  simp [test] at * <;> grind

theorem deduction (a b r s : Prop) (h : test «rabi» True a r) (k : ¬test «rabi» True b s) :
    r ∧ ¬s ∧ test «rabi» False a r := by
  simp [test] at * <;> grind

end Talmud.MoneyControl
