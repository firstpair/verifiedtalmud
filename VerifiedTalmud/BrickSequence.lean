import VerifiedTalmud.Catalog

namespace Talmud.BrickSequence
open Catalog
set_option autoImplicit false

def sequence (p : Person) (b f : Nat) := p=«rava» ∧ (b<f)

theorem cut (b f t : Nat) (x : sequence «rava» b f) (y : b≤t) (z : t<f) : 0<f-t ∧ f-t≤f-b := by
  unfold sequence at *
  grind

theorem delay (b f d : Nat) (x : sequence «rava» b f) : sequence «rava» (b+d) f ↔ d<f-b := by
  unfold sequence at *
  grind

end Talmud.BrickSequence
