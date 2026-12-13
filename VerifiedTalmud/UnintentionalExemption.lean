import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 35a:11-12. Rava invokes the consequence for an intentional act to explain monetary exemption even in the inadvertent case.
MODEL: Separate the counterfactual premise from actual intent. Assume only the proposed direction of implication.
-/
namespace Talmud.UnintentionalExemption
open Catalog

def test (v : Person) (intentionalConsequence exempt : Prop) := v=«rava» ∧ (intentionalConsequence → exempt)

theorem counter (i e : Prop) :
    ¬test «rava» i e ↔ i ∧ ¬e := by
  simp [test] at * <;> grind

theorem reverse (e : Prop) :
    (test «rava» True e ∧ test «rava» False e) ↔ e := by
  simp [test] at * <;> grind

end Talmud.UnintentionalExemption
