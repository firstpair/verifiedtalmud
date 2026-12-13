import VerifiedTalmud.Catalog

namespace Talmud.SodomTolls
open Catalog
set_option autoImplicit false

def toll (f w a t : Nat) := (a=f+2*w ∧ t=4*f+8*w)

theorem scale (f w a t : Nat) (x : toll f w a t) : t=4*a ∧ (t=8*(f+w) ↔ f=0) := by
  unfold toll at *
  grind

theorem recover (f w a t : Nat) (x : toll f w a t) : w=a-(f+w) ∧ t-4*(f+w)=4*w := by
  unfold toll at *
  grind

end Talmud.SodomTolls
