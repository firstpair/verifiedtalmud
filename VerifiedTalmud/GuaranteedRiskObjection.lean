import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 70b:4-6. Abaye distinguishes the reports by owner risk while Rava objects that retaining both risks defeats a guarantee.
MODEL: Compare the disputed branch only. Track owner exposure to accident and depreciation and the proposed guarantee label. Model Rava’s objection as excluding their conjunction, leaving mixed allocations open.
-/
namespace Talmud.GuaranteedRiskObjection
open Catalog

def test (v : Person) (a d g : Prop) := v=«abaye» ∧ a ∧ d ∨ v=«rava» ∧ ¬(g ∧ a ∧ d)

theorem criterion (a d g : Prop) (q : test «abaye» a d g) :
    test «rava» a d g ↔ ¬g := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (a d g : Prop) (q : ¬test «rava» a d g) :
    test «abaye» a d g ∧ test «rava» False d g ∧ test «rava» a False g := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.GuaranteedRiskObjection
