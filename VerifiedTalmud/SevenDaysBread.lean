import VerifiedTalmud.Catalog

namespace Talmud.SevenDaysBread
open Catalog
set_option autoImplicit false

def candidate (p : Person) (l d : Prop) := p=«rabbi-shimon-b-lakish» ∧ (l ∧ d)

theorem time (l d : Prop) (h : l) (x : ¬d) : ¬candidate «rabbi-shimon-b-lakish» l d ∧ candidate «rabbi-shimon-b-lakish» l True ∧ ¬(l → d) := by
  unfold candidate at *
  grind

theorem location (d : Prop) : (candidate «rabbi-shimon-b-lakish» True d ∧ ¬candidate «rabbi-shimon-b-lakish» False d) ↔ d := by
  unfold candidate at *
  grind

end Talmud.SevenDaysBread
