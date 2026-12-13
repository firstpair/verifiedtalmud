import VerifiedTalmud.Catalog

namespace Talmud.ParentalCompulsion
open Catalog
set_option autoImplicit false

def duty (p : Person) (n f : Prop) := p=«rabbi-yonatan» ∧ (n → f)

theorem change (n f : Prop) (a : n) (b : ¬f) : ¬duty «rabbi-yonatan» n f ∧ duty «rabbi-yonatan» n True := by
  unfold duty at *
  grind

theorem limit (n f : Prop) (x : duty «rabbi-yonatan» n f) (v : ¬f) : ¬n ∧ ¬duty «rabbi-yonatan» True f := by
  unfold duty at *
  grind

end Talmud.ParentalCompulsion
