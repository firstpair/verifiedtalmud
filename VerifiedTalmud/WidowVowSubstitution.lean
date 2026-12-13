import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 34b:7. Rabban Gamliel the Elder substitutes a vow to the orphans when the court refrains from administering an oath.
MODEL: Compare the two authentication routes for an otherwise eligible widow.
-/
namespace Talmud.WidowVowSubstitution
open Catalog

def test (v : Person) (o w r : Prop) := v=«rabban-gamliel-hazaken-(i)» ∧ (o ∨ r ∧ w)

theorem criterion (o w r : Prop) :
    test «rabban-gamliel-hazaken-(i)» o w r ∧ ¬o ↔ ¬o ∧ w ∧ r := by
  simp [test] at * <;> grind

theorem boundary (o w : Prop) :
    (test «rabban-gamliel-hazaken-(i)» o w True ↔ test «rabban-gamliel-hazaken-(i)» o w False) ↔ o ∨ ¬w := by
  simp [test] at * <;> grind

end Talmud.WidowVowSubstitution
