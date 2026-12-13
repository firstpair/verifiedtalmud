import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 9a:23. Rav Nahman reports Rabbah bar Avuha’s inference from the herd mention to a different offering.
MODEL: In the proposed two-reading comparison require the herd clause to have an application and exclude cattle from the Paschal offering itself.
-/
namespace Talmud.HerdVerseNecessity
open Catalog

def test (v w : Person) (p s : Prop) := v=«rav-nachman-b-yaakov» ∧ w=«rabbah-b-avuha» ∧ (p ∨ s)

theorem criterion (p s : Prop) (h : test «rav-nachman-b-yaakov» «rabbah-b-avuha» p s) :
    (¬p → s) ∧ (¬s → p) := by
  simp [test,«rav-nachman-b-yaakov»,«rabbah-b-avuha»] at * <;> grind

theorem boundary (s : Prop) :
    test «rav-nachman-b-yaakov» «rabbah-b-avuha» True s ∧ (test «rav-nachman-b-yaakov» «rabbah-b-avuha» False s ↔ s) := by
  simp [test,«rav-nachman-b-yaakov»,«rabbah-b-avuha»] at * <;> grind

end Talmud.HerdVerseNecessity
