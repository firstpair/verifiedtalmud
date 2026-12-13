import VerifiedTalmud.Catalog

namespace Talmud.FailedCondition
open Catalog
set_option autoImplicit false

/- Rival explanations for the same negative ruling. -/
def obstacle (p : Person) (action certain : Prop) :=
  (p = «rabbi-yochanan-b-napacha» ∧ ¬action) ∨ (p = «rabbi-shimon-b-lakish» ∧ ¬certain)

theorem same_verdict (a c : Prop) :
    (obstacle «rabbi-yochanan-b-napacha» a c ↔ obstacle «rabbi-shimon-b-lakish» a c) ↔ (a ↔ c) := by
  simp [obstacle,show «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» by decide,
    show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]
  grind

theorem disagreement (a c : Prop) :
    obstacle «rabbi-yochanan-b-napacha» a c ∧ ¬obstacle «rabbi-shimon-b-lakish» a c ↔ ¬a ∧ c := by
  simp [obstacle,show «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» by decide,
    show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

end Talmud.FailedCondition
