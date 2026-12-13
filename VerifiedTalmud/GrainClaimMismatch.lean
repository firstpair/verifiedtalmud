import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 38b:15-16. Rabban Gamliel imposes an oath for a wheat claim answered with barley unlike the matching-kind rule.
MODEL: Test relevance of an otherwise sufficient partial admission. Use inclusion in the claimed category for the collective rule and compare the explicit wheat and barley exception.
-/
namespace Talmud.GrainClaimMismatch
open Catalog

def test (v : Person) (g m p : Prop) := v=«rabban-gamliel» ∧ (p ∧ (g ∨ m))

theorem criterion (m p : Prop) :
    test «rabban-gamliel» True m p ∧ ¬test «rabban-gamliel» False m p ↔ ¬m ∧ p := by
  simp [test] at * <;> grind

theorem boundary (g p : Prop) :
    (test «rabban-gamliel» g True p ↔ test «rabban-gamliel» g False p) ↔ g ∨ ¬p := by
  simp [test] at * <;> grind

end Talmud.GrainClaimMismatch
