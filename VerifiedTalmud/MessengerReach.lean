import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 1:1:1. Rabban Gamliel adds named localities and Rabban Shimon ben Gamliel adds jurisdiction crossings.
MODEL: Compare the additions to the shared overseas trigger without assuming either authority exhaustively rejects the other extension.
-/
namespace Talmud.MessengerReach
open Catalog

def test (v : Person) (o r j : Prop) := o ∨ (v=«rabban-gamliel» ∧ r ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ j)

theorem criterion (o r j : Prop) :
    (test «rabban-gamliel» o r j ↔ test «rabban-shimon-b-gamliel-(ii)» o r j) ↔ o ∨ (r ↔ j) := by
  simp [test,«rabban-gamliel»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (o r j : Prop) (q : test «rabban-gamliel» o r j) (h : ¬test «rabban-shimon-b-gamliel-(ii)» o r j) :
    test «rabban-shimon-b-gamliel-(ii)» o j r ∧ ¬test «rabban-gamliel» o j r ∧ ¬o := by
  simp [test,«rabban-gamliel»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.MessengerReach
