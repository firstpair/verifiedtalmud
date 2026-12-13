import VerifiedTalmud.Catalog

namespace Talmud.RoyalLupines
open Catalog
set_option autoImplicit false

def block (p : Person) (k l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (k ∨ ¬l)

theorem royal (k l : Prop) : ¬block «rabbi-yochanan-b-napacha» k l ↔ ¬k ∧ l := by
  unfold block at *
  grind

theorem audience (k : Prop) : block «rabbi-yochanan-b-napacha» k False ∧ ¬block «rabbi-yochanan-b-napacha» k True ↔ ¬k := by
  unfold block at *
  grind

end Talmud.RoyalLupines
