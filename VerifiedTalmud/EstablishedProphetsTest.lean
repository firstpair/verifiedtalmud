import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 89b:6-7. Abraham at Moriah and Elijah at Carmel test the proposed requirement of a fresh prophetic sign.
MODEL: Model two cases without a new sign, with a common switch for whether established reputation counts. Allow independent sign evidence for the comparison.
-/
namespace Talmud.EstablishedProphetsTest
open Catalog

def test (v w : Person) (e a b x y : Prop) := v=«abraham» ∧ w=«elijah» ∧ ((a ∨ e ∧ x) ∧ (b ∨ e ∧ y))

theorem criterion (x y : Prop) :
    test «abraham» «elijah» True False False x y ↔ x ∧ y := by
  simp [test,«abraham»,«elijah»] at * <;> grind

theorem boundary (a b : Prop) :
    test «abraham» «elijah» True a b True True ∧ ¬test «abraham» «elijah» False a b True True ↔ ¬a ∨ ¬b := by
  simp [test,«abraham»,«elijah»] at * <;> grind

end Talmud.EstablishedProphetsTest
