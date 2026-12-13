import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 107a:10. Abaye restricts the exclusive wine wording to calling for the cup of blessing against the objection from other beverages.
MODEL: Compare an unrestricted reading with the special-cup reading, assuming ordinary beverages receive their own blessing.
-/
namespace Talmud.CupFormulaRestriction
open Catalog

def test (v : Person) (narrow wine formalCup : Prop) := v=«abaye» ∧ (wine ∨ narrow ∧ ¬formalCup)

theorem criterion (w c : Prop) :
    test «abaye» True w c ∧ ¬test «abaye» False w c ↔ ¬w ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (n w : Prop) :
    test «abaye» n w False ∧ ¬test «abaye» n w True ↔ n ∧ ¬w := by
  simp [test] at * <;> grind

end Talmud.CupFormulaRestriction
