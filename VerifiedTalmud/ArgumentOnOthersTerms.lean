import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 21b:7-9. The reply allows Rabbi Akiva to argue on the Sages’ terms even if he agrees generally with Rabbi Shimon.
MODEL: Compare the general any-amount route with the narrower argument from explicit specification plus transfer to an unspecified oath. No attribution of a final general view.
-/
namespace Talmud.ArgumentOnOthersTerms
open Catalog

def test (v w : Person) (g e t : Prop) := v=«rabbi-akiva» ∧ w=«shimon-bar-yochai» ∧ (g ∨ (e ∧ t))

theorem criterion (e t : Prop) :
    test «rabbi-akiva» «shimon-bar-yochai» True e t ∧ test «rabbi-akiva» «shimon-bar-yochai» False e t ↔ e ∧ t := by
  simp [test,«rabbi-akiva»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (g e t : Prop) (h : test «rabbi-akiva» «shimon-bar-yochai» g e t) (q : ¬t) :
    g ∧ ¬test «rabbi-akiva» «shimon-bar-yochai» False e t := by
  simp [test,«rabbi-akiva»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ArgumentOnOthersTerms
