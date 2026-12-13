import VerifiedTalmud.Catalog

namespace Talmud.ShieldName
open Catalog
set_option autoImplicit false

def similar (p : Person) (l s e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((l → ¬e) ∧ s ∧ e)

theorem objection (l s e : Prop) (x : similar «rabbi-yochanan-b-napacha» l s e) : ¬l ∧ ¬(s → l) := by
  unfold similar at *
  grind

theorem dependency (l s e : Prop) (x : similar «rabbi-yochanan-b-napacha» l s e) (f : Prop → Prop) (a : f s ↔ e) : ¬(f s ↔ l) := by
  unfold similar at *
  grind

end Talmud.ShieldName
