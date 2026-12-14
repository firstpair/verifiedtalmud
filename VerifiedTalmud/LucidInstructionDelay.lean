import VerifiedTalmud.Catalog

namespace Talmud.LucidInstructionDelay
open Catalog
set_option autoImplicit false

def permit (p : Person) (r t : Nat) := p=«rabbi-shimon-b-lakish» ∨ (p=«rabbi-yochanan-b-napacha» ∧ r≤t)

theorem division (r t : Nat) : (permit «rabbi-shimon-b-lakish» r t ∧ ¬permit «rabbi-yochanan-b-napacha» r t ↔ t<r) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold permit at *
  grind

theorem wait (r t w : Nat) (h : t<r) : (permit «rabbi-yochanan-b-napacha» r (t+w) ↔ r-t≤w) ∧ permit «rabbi-shimon-b-lakish» r t := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold permit at *
  grind

end Talmud.LucidInstructionDelay
