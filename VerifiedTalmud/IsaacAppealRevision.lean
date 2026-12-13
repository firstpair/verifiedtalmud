import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 6a:18. Isaac appeals for Esau despite the first moral objection but withdraws the appeal after learning of prospective wrongdoing.
MODEL: Compare an immediate veto with the distinction made in the dialogue. Model the persistence of the appeal only, not a grant of favor.
-/
namespace Talmud.IsaacAppealRevision
open Catalog

def test (v : Person) (son : Person) (firstVeto wicked futureWrong : Prop) := v=«isaac» ∧ son=«esau» ∧ ¬futureWrong ∧ (firstVeto → ¬wicked)

theorem criterion (w f : Prop) :
    test «isaac» «esau» False w f ∧ ¬test «isaac» «esau» True w f ↔ w ∧ ¬f := by
  simp [test,«isaac»,«esau»] at * <;> grind

theorem boundary (w : Prop) :
    test «isaac» «esau» False w False ∧ ¬test «isaac» «esau» False w True := by
  simp [test,«isaac»,«esau»] at * <;> grind

end Talmud.IsaacAppealRevision
