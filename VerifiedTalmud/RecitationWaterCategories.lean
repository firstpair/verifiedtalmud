import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 25b:12. The qualification about adding water applies to urine rather than either excluded kind of water.
MODEL: Model the two excluded kinds as separate flags and assume adequate dilution in the remaining case.
-/
namespace Talmud.RecitationWaterCategories
open Catalog

def test (f s d : Prop) := ¬f ∧ ¬s ∧ d

theorem criterion (f s d : Prop) :
    d ∧ ¬test f s d ↔ d ∧ (f ∨ s) := by
  simp [test] at * <;> grind

theorem boundary (f s : Prop) :
    (test f s True ↔ test f s False) ↔ f ∨ s := by
  simp [test] at * <;> grind

end Talmud.RecitationWaterCategories
