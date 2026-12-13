import VerifiedTalmud.Catalog

namespace Talmud.HouseAnalogy
open Catalog
set_option autoImplicit false

def objects (p : Person) (s k m : Prop) := p=«rava» ∧ (s ∧ ¬k ∧ ¬m)

theorem paired (s k m : Prop) (h : objects «rava» s k m) : (k ↔ m) ∧ ¬(s → k) := by
  unfold objects at *
  grind

theorem uniform (b : Prop) : ¬objects «rava» b b b := by
  unfold objects at *
  grind

end Talmud.HouseAnalogy
