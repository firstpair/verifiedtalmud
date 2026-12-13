import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 93a:4-6. Abaye invokes Rabbi Akiva’s concession about sprinkling to challenge Rabbah’s transfer of the passing-vessel rule.
MODEL: Restrict to the ordinary sources cited without overhanging impurity. Compare a proposed extension of the vessel analogy to the concession on water in flight.
-/
namespace Talmud.PassingVesselAnalogy
open Catalog

def test (v : Person) (p s : Prop) := v=«rabbah-b-nachmani» ∧ p ∨ v=«abaye» ∧ p ∧ ¬s

theorem criterion (p s : Prop) :
    (test «rabbah-b-nachmani» p s ∧ ¬test «abaye» p s) ↔ p ∧ s := by
  simp [test,«rabbah-b-nachmani»,«abaye»] at * <;> grind

theorem boundary (p s : Prop) (h : test «rabbah-b-nachmani» p s) :
    (test «abaye» p s ↔ ¬test «abaye» p (¬s)) ∧ test «rabbah-b-nachmani» p (¬s) := by
  simp [test,«rabbah-b-nachmani»,«abaye»] at * <;> grind

end Talmud.PassingVesselAnalogy
