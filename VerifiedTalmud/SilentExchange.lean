import VerifiedTalmud.Catalog

namespace Talmud.SilentExchange
open Catalog
set_option autoImplicit false

def silence (p : Person) (l a : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (¬l ∧ a)

theorem counter (l a : Prop) (x : silence «rabbi-yehoshua-b-hananyah» l a) : ¬(¬l → ¬a) ∧ ¬(a → l) := by
  unfold silence at *
  grind

theorem qualify (l a : Prop) (x : silence «rabbi-yehoshua-b-hananyah» l a) (t : Prop) (v : t ∧ ¬l → ¬a) : ¬t := by
  unfold silence at *
  grind

end Talmud.SilentExchange
