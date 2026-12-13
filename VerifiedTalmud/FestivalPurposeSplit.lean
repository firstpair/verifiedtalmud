import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 20b:12. After an unauthorized offering Rava invokes permission to eat and Rabbah bar Rav Huna invokes the evening altar service.
MODEL: Compare availability of the stated purposes only. Do not read either rationale as an exhaustive ruling on validity.
-/
namespace Talmud.FestivalPurposeSplit
open Catalog

def test (v : Person) (meal evening : Prop) := v=«rava» ∧ meal ∨ v=«rabbah-b-rav-huna» ∧ evening

theorem criterion (m e : Prop) :
    (test «rava» m e ↔ test «rabbah-b-rav-huna» m e) ↔ (m ↔ e) := by
  simp [test,«rava»,«rabbah-b-rav-huna»] at * <;> grind

theorem boundary (m e : Prop) :
    (test «rava» m e ∨ test «rabbah-b-rav-huna» m e) ∧ ¬(test «rava» m e ∧ test «rabbah-b-rav-huna» m e) ↔ (m ∧ ¬e) ∨ (e ∧ ¬m) := by
  simp [test,«rava»,«rabbah-b-rav-huna»] at * <;> grind

end Talmud.FestivalPurposeSplit
