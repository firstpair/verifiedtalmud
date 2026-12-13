import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 32b:14. Ulla proposes opening with a question about rebutting the witnesses and Rabbah objects to favor that is another’s detriment.
MODEL: Compare the positive defense consideration with the proposed additional constraint that the opening not inculpate another party. These are tests of the objection, not the final court procedure.
-/
namespace Talmud.FavorableOpeningChallenge
open Catalog

def test (v : Person) (f d : Prop) := f ∧ (v=«ulla» ∨ v=«rabbah-b-nachmani» ∧ ¬d)

theorem criterion (f d : Prop) :
    test «ulla» f d ∧ ¬test «rabbah-b-nachmani» f d ↔ f ∧ d := by
  simp [test,«ulla»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (f d : Prop) :
    (test «rabbah-b-nachmani» f d ∧ test «rabbah-b-nachmani» f (¬d)) ↔ False := by
  simp [test,«ulla»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.FavorableOpeningChallenge
