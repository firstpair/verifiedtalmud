import VerifiedTalmud.Catalog

namespace Talmud.SamuelLocation
open Catalog
set_option autoImplicit false

def reading (p : Person) (s l : Prop) := p=«samuel-(prophet)» ∧ (¬s ∧ (s ∨ l))

theorem attachment (s l : Prop) (x : reading «samuel-(prophet)» s l) : l ∧ ¬(l → s) := by
  unfold reading at *
  grind

theorem exclusive (s l : Prop) (x : reading «samuel-(prophet)» s l) : ¬ reading «samuel-(prophet)» l s ∧ ¬ reading «samuel-(prophet)» s (¬l) := by
  unfold reading at *
  grind

end Talmud.SamuelLocation
