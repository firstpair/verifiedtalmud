import VerifiedTalmud.Catalog

namespace Talmud.WeeksNotSeventy
open Catalog
set_option autoImplicit false

def double (m f a b : Nat) := (f=2*m ∧ b=2*a)

theorem total (m f a b : Nat) (x : double m f a b) : f+b=2*(m+a) ∧ (f=70 → m=35) := by
  unfold double at *
  grind

theorem reading (f b : Nat) (x : double 7 f 33 b) : f=2*7 ∧ f+b=80 ∧ f≠70 := by
  unfold double at *
  grind

end Talmud.WeeksNotSeventy
