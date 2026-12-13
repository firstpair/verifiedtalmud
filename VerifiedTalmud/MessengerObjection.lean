import VerifiedTalmud.Catalog

namespace Talmud.MessengerObjection
open Catalog
set_option autoImplicit false

def answer (p : Person) (m e s : Prop) := p=«shmuel-(amora)» ∧ ((m → ¬e) ∧ s)

theorem survival (m e s : Prop) (h : answer «shmuel-(amora)» m e s) (x : m) : ¬e ∧ s := by
  unfold answer at *
  grind

theorem unsettled (m : Prop) : (answer «shmuel-(amora)» m True True ∧ answer «shmuel-(amora)» m False True) ↔ ¬m := by
  unfold answer at *
  grind

end Talmud.MessengerObjection
