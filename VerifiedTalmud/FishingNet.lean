import VerifiedTalmud.Catalog

namespace Talmud.FishingNet
open Catalog
set_option autoImplicit false

def release (p : Person) (r a : Prop) := p=«rava» ∧ (r ∧ a)

theorem restoration (r a : Prop) (x : r) : (release «rava» r a ↔ a) ∧ ¬ release «rava» r False := by
  unfold release at *
  grind

theorem deadlines (r a t : Nat) : release «rava» (r≤t) (a≤t) ↔ max r a≤t := by
  unfold release at *
  grind

end Talmud.FishingNet
