import VerifiedTalmud.Catalog

namespace Talmud.JustPromise
open Catalog
set_option autoImplicit false

def promise (p : Person) (h f r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (h ∧ (r ↔ ¬f))

theorem change (h f r : Prop) (x : promise «rabbi-yochanan-b-napacha» h f r) : (h ∧ ¬f ↔ r) ∧ (f → ¬r) := by
  unfold promise at *
  grind

theorem distinction (f : Prop) : promise «rabbi-yochanan-b-napacha» True f (¬f) ∧ ¬promise «rabbi-yochanan-b-napacha» False f (¬f) := by
  unfold promise at *
  grind

end Talmud.JustPromise
