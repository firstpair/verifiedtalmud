import VerifiedTalmud.Catalog

namespace Talmud.SeparatePain
open Catalog
set_option autoImplicit false

def compensation (d p a b : Nat) := (a=d+p ∧ b=d+p)

theorem parity (d p a b : Nat) (x : compensation d p a b) : a=b ∧ (d<a ↔ 0<p) := by
  unfold compensation at *
  grind

theorem recover (d p e q a b : Nat) (x : compensation d p a b) (y : compensation e q a b) : (d<e ↔ q<p) ∧ (d=e ↔ p=q) := by
  unfold compensation at *
  grind

end Talmud.SeparatePain
