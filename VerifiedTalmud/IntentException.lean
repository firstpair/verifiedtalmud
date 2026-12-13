import VerifiedTalmud.Catalog

namespace Talmud.IntentException
open Catalog
set_option autoImplicit false

def compatible (p : Person) (u c i : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (u ∧ c → i)

theorem inference (u c i : Prop) (x : compatible «rabbi-yochanan-b-napacha» u c i) (a : ¬i) : u → ¬c := by
  unfold compatible at *
  grind

theorem escape (u i : Prop) : compatible «rabbi-yochanan-b-napacha» u False i ∧ ¬compatible «rabbi-yochanan-b-napacha» u True i ↔ u ∧ ¬i := by
  unfold compatible at *
  grind

end Talmud.IntentException
