import VerifiedTalmud.Catalog

namespace Talmud.EstateErosion
open Catalog
set_option autoImplicit false

def exception (p : Person) (i m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i ∨ m)

theorem difference (i m : Prop) : exception «rabbi-yochanan-b-napacha» i m ∧ ¬i ↔ ¬i ∧ m := by
  unfold exception at *
  grind

theorem allocation (i m : Prop) (x : ¬i) (y : ¬m) (s : Prop) (h : ¬s → exception «rabbi-yochanan-b-napacha» i m) : s ∧ ¬exception «rabbi-yochanan-b-napacha» i m := by
  unfold exception at *
  grind

end Talmud.EstateErosion
