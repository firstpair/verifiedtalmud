import VerifiedTalmud.Catalog

namespace Talmud.ConfessionClasses
open Catalog

/- SOURCE: Shevuot 13b:5–7.
MODELING: Test coverage by the scapegoat for other transgressions only, restricting persons to priests and ordinary Israelites. -/

def confessionClasses (p : Person) (priest : Prop) (other : Prop) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (other)) ∨ (p=«shimon-bar-yochai» ∧ (other ∧ ¬priest))

theorem contrast (priest : Prop) (other : Prop) : confessionClasses «rabbi-yehudah-b-ilai» priest other ∧ ¬confessionClasses «shimon-bar-yochai» priest other ↔ other ∧ priest := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold confessionClasses; grind

theorem intersection (priest : Prop) (other : Prop) : confessionClasses «rabbi-yehudah-b-ilai» priest other ∧ confessionClasses «shimon-bar-yochai» priest other ↔ other ∧ ¬priest := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold confessionClasses; grind

end Talmud.ConfessionClasses
