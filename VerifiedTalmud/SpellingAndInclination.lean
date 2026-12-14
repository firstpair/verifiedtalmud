import VerifiedTalmud.Catalog

namespace Talmud.SpellingAndInclination
open Catalog

/- SOURCE: Berakhot 61a:4.
MODELING: Represent Nahman bar Yitzhak’s counterexample with the animal behavior as sufficient evidence for inclination. Distinguish necessity of the spelling from its possible significance elsewhere. -/

def witness (p : Person) (doubled : Prop) (inclination : Prop) (behavior : Prop) := p=«rav-nahman-b-yitzhak» ∧ ¬doubled ∧ behavior ∧ (behavior → inclination)

theorem directionalObjection (doubled : Prop) (inclination : Prop) (behavior : Prop) : witness «rav-nahman-b-yitzhak» doubled inclination behavior → ¬(inclination → doubled) ∧ (doubled → inclination) := by
  unfold witness at *
  grind

theorem missingBridge (doubled : Prop) (inclination : Prop) (behavior : Prop) : behavior → ¬doubled → (inclination → doubled) → ¬(behavior → inclination) := by
  grind

end Talmud.SpellingAndInclination
