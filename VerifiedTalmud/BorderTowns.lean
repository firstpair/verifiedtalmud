import VerifiedTalmud.Catalog

namespace Talmud.BorderTowns
open Catalog
set_option autoImplicit false

def listed (p : Person) (w b : Prop) := (p=«rabbi-shimon-b-lakish» ∧ w) ∨ (p=«rabbi-yose-b-chanina» ∧ b)

theorem agreement (w b : Prop) : (listed «rabbi-shimon-b-lakish» w b ↔ listed «rabbi-yose-b-chanina» w b) ↔ (w ↔ b) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yose-b-chanina» := by decide
  unfold listed at *
  grind

theorem diagnostic (w b : Prop) (h : listed «rabbi-yose-b-chanina» w b) (k : ¬listed «rabbi-shimon-b-lakish» w b) : b ∧ ¬w ∧ listed «rabbi-shimon-b-lakish» b w := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yose-b-chanina» := by decide
  unfold listed at *
  grind

end Talmud.BorderTowns
