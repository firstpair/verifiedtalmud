import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 7a:2-3. Rav Yosef and Rabbah locate the dispute over collections from heirs differently.
MODEL: Model the first tanna’s positive result by allowing oral claims generally or only treating a scriptural claim as written. Limit comparison to obligations without a private document.
-/
namespace Talmud.OralAndScripturalDebts
open Catalog

def test (v : Person) (d s : Prop) := d ∧ (v=«rav-yosef-b-chiyya» ∨ v=«rabbah-b-nachmani» ∧ s)

theorem criterion (d s : Prop) :
    test «rav-yosef-b-chiyya» d s ∧ ¬test «rabbah-b-nachmani» d s ↔ d ∧ ¬s := by
  simp [test,«rav-yosef-b-chiyya»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (d s : Prop) :
    (test «rav-yosef-b-chiyya» d s ↔ test «rabbah-b-nachmani» d s) ↔ (d → s) := by
  simp [test,«rav-yosef-b-chiyya»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.OralAndScripturalDebts
