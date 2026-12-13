import VerifiedTalmud.Catalog

namespace Talmud.DignityClasses
open Catalog

/- SOURCE: Bava Kamma 86a:10–12.
MODELING: Compare Meir’s uniform benchmark with Shimon’s distinction. Model the class assigned to the person humiliated, not an amount. -/

def dignityClasses (p : Person) (wealthy : Prop) (poorer : Prop) :=
 (p=«rabbi-meir» ∧ (wealthy ∨ poorer)) ∨ (p=«shimon-bar-yochai» ∧ (wealthy))

theorem contrast (wealthy : Prop) (poorer : Prop) : dignityClasses «rabbi-meir» wealthy poorer ∧ ¬dignityClasses «shimon-bar-yochai» wealthy poorer ↔ poorer ∧ ¬wealthy := by
  have ne : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold dignityClasses; grind

theorem intersection (wealthy : Prop) (poorer : Prop) : dignityClasses «rabbi-meir» wealthy poorer ∧ dignityClasses «shimon-bar-yochai» wealthy poorer ↔ wealthy := by
  have ne : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold dignityClasses; grind

end Talmud.DignityClasses
