import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 23a:5-9. Rav Nahman places the intent requirement at signature for Rabbi Meir.
MODEL: Require delivery throughout. Compare testing intent at writing with testing it at signature, abstracting from all other defects in the found document.
-/
namespace Talmud.SignatureIntentReconstruction
open Catalog

def test (v w : Person) (a s d t : Prop) := v=«rav-nachman-b-yaakov» ∧ w=«rabbi-meir» ∧ (d ∧ ((t ∧ s) ∨ (¬t ∧ a)))

theorem criterion (a s d : Prop) :
    test «rav-nachman-b-yaakov» «rabbi-meir» a s d True ∧ ¬test «rav-nachman-b-yaakov» «rabbi-meir» a s d False ↔ d ∧ s ∧ ¬a := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-meir»] at * <;> grind

theorem boundary (a s d : Prop) :
    (test «rav-nachman-b-yaakov» «rabbi-meir» a s d True ↔ test «rav-nachman-b-yaakov» «rabbi-meir» a s d False) ↔ ¬d ∨ (a ↔ s) := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-meir»] at * <;> grind

end Talmud.SignatureIntentReconstruction
