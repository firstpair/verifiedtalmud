import VerifiedTalmud.Catalog

namespace Talmud.JudgmentBooks
open Catalog
set_option autoImplicit false

def life (p : Person) (r w m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (r ∨ ¬w ∧ m)

theorem dependence (r w m : Prop) : ¬(life «rabbi-yochanan-b-napacha» r w m ↔ life «rabbi-yochanan-b-napacha» r w (¬m)) ↔ ¬r ∧ ¬w := by
  unfold life at *
  grind

theorem classification (r w : Prop) (a : ¬(r ∧ w)) : (life «rabbi-yochanan-b-napacha» r w False ↔ r) ∧ (¬life «rabbi-yochanan-b-napacha» r w True ↔ w) := by
  unfold life at *
  grind

end Talmud.JudgmentBooks
