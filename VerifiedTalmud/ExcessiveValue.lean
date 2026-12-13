import VerifiedTalmud.Catalog

namespace Talmud.ExcessiveValue
open Catalog
set_option autoImplicit false

def report (p : Person) (v o : Prop) := v ∧ (p=«rabbi-yochanan-b-napacha» ∧ o ∨ p=«rabbi-shimon-b-lakish» ∧ ¬o)

theorem gap (v : Prop) : report «rabbi-yochanan-b-napacha» v True ∧ report «rabbi-shimon-b-lakish» v False ↔ v := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold report at *
  grind

theorem identify (p : Person) (v o : Prop) (h : report p v o) : v ∧ (p=«rabbi-yochanan-b-napacha» ↔ o) ∧ (p=«rabbi-shimon-b-lakish» ↔ ¬o) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold report at *
  grind

end Talmud.ExcessiveValue
