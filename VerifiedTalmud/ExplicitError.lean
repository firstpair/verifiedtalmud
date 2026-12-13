import VerifiedTalmud.Catalog

namespace Talmud.ExplicitError
open Catalog
set_option autoImplicit false

def finality (p : Person) (e r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (r ↔ ¬e)

theorem diagnose (e f : Prop) (a : finality «rabbi-yochanan-b-napacha» e True) (b : finality «rabbi-yochanan-b-napacha» f False) : ¬e ∧ f ∧ ¬(e ↔ f) := by
  unfold finality at *
  grind

theorem consistent (e f r : Prop) (a : finality «rabbi-yochanan-b-napacha» e r) (b : finality «rabbi-yochanan-b-napacha» f r) : (e ↔ f) ∧ ¬finality «rabbi-yochanan-b-napacha» (¬e) r := by
  unfold finality at *
  grind

end Talmud.ExplicitError
