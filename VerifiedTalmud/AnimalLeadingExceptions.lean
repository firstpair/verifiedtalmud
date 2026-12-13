import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 2:8:2. Shmuel is cited for a pierced horn exception and for an ill-tempered ox with its own restraint.
MODEL: Compare the two stated grounds for permission only, assuming the corresponding equipment in each branch. Do not infer an exhaustive law from these examples.
-/
namespace Talmud.AnimalLeadingExceptions
open Catalog

def test (v : Person) (pierced unruly proper : Prop) := v=«shmuel-(amora)» ∧ (pierced ∨ unruly ∧ proper)

theorem criterion (p u q : Prop) :
    test «shmuel-(amora)» p u q ∧ ¬test «shmuel-(amora)» False u q ↔ p ∧ (¬u ∨ ¬q) := by
  simp [test] at * <;> grind

theorem boundary (p u : Prop) :
    test «shmuel-(amora)» p u True ∧ ¬test «shmuel-(amora)» p u False ↔ ¬p ∧ u := by
  simp [test] at * <;> grind

end Talmud.AnimalLeadingExceptions
