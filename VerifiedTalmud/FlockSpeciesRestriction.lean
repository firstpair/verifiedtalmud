import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 9a:15-18. Rava requires both species of the flock. Mani locates an exclusion in age and sex instead.
MODEL: Compare lamb and kid candidates using first year and male status, with an alternative limited to sheep. Isolate only the proposed textual filters.
-/
namespace Talmud.FlockSpeciesRestriction
open Catalog

def test (v : Person) (speciesExclusion sheep firstYear male : Prop) := v=«rava» ∧ firstYear ∧ male ∧ (¬speciesExclusion ∨ sheep)

theorem criterion (s f m : Prop) :
    test «rava» False s f m ∧ ¬test «rava» True s f m ↔ ¬s ∧ f ∧ m := by
  simp [test] at * <;> grind

theorem boundary (f m : Prop) :
    test «rava» False True f m ∧ test «rava» False False f m ↔ f ∧ m := by
  simp [test] at * <;> grind

end Talmud.FlockSpeciesRestriction
