import VerifiedTalmud.Catalog

namespace Talmud.SunsetAttention
open Catalog
set_option autoImplicit false

def permissions (p : Person) (i v y s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (y ∧ (s ↔ i ∧ v))

theorem difference (i v y s : Prop) (x : permissions «rabbi-yochanan-b-napacha» i v y s) : (y ∧ ¬s) ↔ ¬i ∨ ¬v := by
  unfold permissions at *
  grind

theorem repair (i v y s : Prop) (x : permissions «rabbi-yochanan-b-napacha» i v y s) (z : ¬s) : (permissions «rabbi-yochanan-b-napacha» True v y True ∨ permissions «rabbi-yochanan-b-napacha» i True y True) ↔ (i ↔ ¬v) := by
  unfold permissions at *
  grind

end Talmud.SunsetAttention
