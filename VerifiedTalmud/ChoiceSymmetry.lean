import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 25a:13-14. Rava proposes independence from who decides. Rav Mesharshiya challenges it with a directional contrast.
MODEL: Model only the proposed explanation and objection as stated before any answer.
-/
namespace Talmud.ChoiceSymmetry
open Catalog

def test (v : Person) (own others : Prop) := (v=«rava» ∧ (own ↔ others)) ∨ (v=«rav-mesharshiya» ∧ ¬own ∧ others)

theorem exclusion (o t : Prop) (h : test «rav-mesharshiya» o t) :
    ¬test «rava» o t := by
  simp [test,«rava»,«rav-mesharshiya»] at * <;> grind

theorem converse (o t : Prop) :
    ¬test «rava» o t ∧ ¬test «rav-mesharshiya» o t ↔ o ∧ ¬t := by
  simp [test,«rava»,«rav-mesharshiya»] at * <;> grind

end Talmud.ChoiceSymmetry
