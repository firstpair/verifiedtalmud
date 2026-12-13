import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 9b:3-5. Rabban Shimon ben Gamliel restricts the accommodations to divorce writs. The reconstructed teaching covers reading and signing.
MODEL: Assume both accommodations available where permitted. Test only these skills.
-/
namespace Talmud.SignatureAssistance
open Catalog

def test (v : Person) (divorce read sign : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (divorce ∨ read ∧ sign)

theorem gap (r s : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» True r s ∧ ¬test «rabban-shimon-b-gamliel-(ii)» False r s) ↔ ¬r ∨ ¬s := by
  simp [test] at * <;> grind

theorem benefit (r : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» False r True ∧ ¬test «rabban-shimon-b-gamliel-(ii)» False r False) ↔ r := by
  simp [test] at * <;> grind

end Talmud.SignatureAssistance
