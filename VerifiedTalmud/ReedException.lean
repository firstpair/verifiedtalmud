import VerifiedTalmud.Catalog

namespace Talmud.ReedException
open Catalog
set_option autoImplicit false

def deadline (speaker : Person) (r f p : Prop) := speaker=«rabbi-yochanan-b-napacha» ∧ (¬r ∧ (f ∧ ¬p))

theorem correction (f p : Prop) : (deadline «rabbi-yochanan-b-napacha» False f p ∧ ¬ deadline «rabbi-yochanan-b-napacha» True f p) ↔ f ∧ ¬p := by
  unfold deadline at *
  grind

theorem persistence (r f : Prop) : ¬ deadline «rabbi-yochanan-b-napacha» r f True ∧ (deadline «rabbi-yochanan-b-napacha» r f False ↔ ¬r ∧ f) := by
  unfold deadline at *
  grind

end Talmud.ReedException
