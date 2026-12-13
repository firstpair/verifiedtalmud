import VerifiedTalmud.Catalog

namespace Talmud.TradeCustom
open Catalog
set_option autoImplicit false

def custom (p : Person) (c t m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((m ↔ c) ∧ (t → ¬c))

theorem professional (c t m : Prop) (x : custom «rabbi-yochanan-b-napacha» c t m) : (t → ¬m) ∧ (m → ¬t) := by
  unfold custom at *
  grind

theorem limits (c : Prop) : custom «rabbi-yochanan-b-napacha» c False c ∧ (custom «rabbi-yochanan-b-napacha» c True False ↔ ¬c) := by
  unfold custom at *
  grind

end Talmud.TradeCustom
