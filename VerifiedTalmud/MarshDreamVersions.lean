import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 57a:16-17. Rav Pappa and Rav Huna son of Rav Yehoshua receive different appointments under two dream accounts.
MODEL: Test two candidate predictors for the reported pair. In the alternative account both enter a marsh but the drum separates them. Make no prediction about actual dreams.
-/
namespace Talmud.MarshDreamVersions
open Catalog

def test (v w : Person) (s d r : Prop) := v=«rav-pappa» ∧ w=«rav-huna-b-r-yehoshua» ∧ ((s ↔ ¬r) ∧ (r → d))

theorem criterion (s d r : Prop) (h : test «rav-pappa» «rav-huna-b-r-yehoshua» s d r) (q : ¬s) :
    d ∧ r := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (s d : Prop) :
    test «rav-pappa» «rav-huna-b-r-yehoshua» s d True ∨ test «rav-pappa» «rav-huna-b-r-yehoshua» s d False ↔ s ∨ d := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.MarshDreamVersions
