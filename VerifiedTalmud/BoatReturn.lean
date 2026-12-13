import VerifiedTalmud.Catalog

namespace Talmud.BoatReturn
open Catalog
set_option autoImplicit false

def anticipate (p : Person) (r s : Prop) := p=«rava» ∧ r ∧ ¬s

theorem limit (r s : Prop) : r ∧ ¬anticipate «rava» r s ↔ r ∧ s := by
  unfold anticipate at *
  grind

theorem observer (r s : Prop) (h : anticipate «rava» r s) : r ∧ ¬anticipate «rava» r True ∧ ¬s := by
  unfold anticipate at *
  grind

end Talmud.BoatReturn
