import VerifiedTalmud.Catalog

namespace Talmud.AccessoryConsent
open Catalog
set_option autoImplicit false

def dispute (p : Person) (i a d : Prop) := p=«rabbi-ila-jerusalem» ∧ ((d → i) ∧ (a → ¬i))

theorem equipment (i a d : Prop) (x : dispute «rabbi-ila-jerusalem» i a d) (y : a) : ¬d ∧ ¬i := by
  unfold dispute at *
  grind

theorem limit (i a : Prop) (x : ¬a) : (dispute «rabbi-ila-jerusalem» i a True ∧ dispute «rabbi-ila-jerusalem» i a False) ↔ i := by
  unfold dispute at *
  grind

end Talmud.AccessoryConsent
