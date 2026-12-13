import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:1:8. Rav allows recovery when the debt is in danger. The passage tests witnesses against a document and then absence against presence of a pledge.
MODEL: Use the two proposed proxies for risk in the cases described. The final citation supports the earlier formulation. Neither proxy is identified with actual financial risk.
-/
namespace Talmud.DocumentaryLoanRisk
open Catalog

def test (v : Person) (pledgeTest document pledge : Prop) := v=«rav» ∧ ((pledgeTest ∧ ¬pledge) ∨ (¬pledgeTest ∧ ¬document))

theorem criterion (d p : Prop) :
    test «rav» True d p ∧ ¬test «rav» False d p ↔ d ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (d p : Prop) :
    (∀ t : Prop, test «rav» t d p) ↔ ¬d ∧ ¬p := by
  constructor
  · intro h
    have a := h True
    have b := h False
    simp [test] at a b <;> grind
  · intro h t
    simp [test] <;> grind

end Talmud.DocumentaryLoanRisk
