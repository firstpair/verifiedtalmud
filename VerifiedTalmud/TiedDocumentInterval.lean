import VerifiedTalmud.Catalog

namespace Talmud.TiedDocumentInterval
open Catalog
set_option autoImplicit false

def opportunity (t d r : Nat) := (t<r ∧ r≤t+d)

theorem window (t d r : Nat) (h : opportunity t d r) : 0<r-t ∧ r-t≤d := by
  unfold opportunity at *
  grind

theorem threshold (t d r : Nat) (h : opportunity t d r) (x : ¬opportunity t (d-1) r) : r=t+d := by
  unfold opportunity at *
  grind

end Talmud.TiedDocumentInterval
