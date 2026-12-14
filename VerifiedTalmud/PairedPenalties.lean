import VerifiedTalmud.Catalog

namespace Talmud.PairedPenalties
open Catalog
set_option autoImplicit false

def reading (p : Person) (s t : Prop) := (p=«rabbi-shimon-b-lakish» ∧ (s ↔ t)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ s ∧ ¬t)

theorem identify (s t : Prop) (y : ¬t) : (s ↔ reading «rabbi-yochanan-b-napacha» s t) ∧ (¬s ↔ reading «rabbi-shimon-b-lakish» s t) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold reading at *
  grind

theorem reverse_direction (s t : Prop) (x : reading «rabbi-shimon-b-lakish» s t) (c : Prop) (k : c → ¬s) : (c → ¬t) ∧ (t → ¬c) := by
  unfold reading at *
  grind

end Talmud.PairedPenalties
