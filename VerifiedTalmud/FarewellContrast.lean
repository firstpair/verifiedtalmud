import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 64a:9-10. Jethro’s farewell to Moses and David’s to Absalom illustrate the contrast between going to peace and in peace. The latter wording is reserved for the deceased.
MODEL: Compare where each reported wording would fit the recommendation. No causal inference about either journey.
-/
namespace Talmud.FarewellContrast
open Catalog

def test (v : Person) (living : Prop) (toPeace : Prop) := (v=«yitro» ∧ toPeace ∨ v=«king-david» ∧ ¬toPeace) ∧ (toPeace ↔ living)

theorem criterion (l t : Prop) :
    test «yitro» l t ↔ test «king-david» (¬l) (¬t) := by
  simp [test,«yitro»,«king-david»] at * <;> grind

theorem boundary (l : Prop) :
    ¬(test «yitro» l True ∧ test «king-david» l False) ∧ (test «yitro» l True ∨ test «king-david» l False) := by
  simp [test,«yitro»,«king-david»] at * <;> grind

end Talmud.FarewellContrast
