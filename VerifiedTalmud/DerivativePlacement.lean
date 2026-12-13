import VerifiedTalmud.Catalog

namespace Talmud.DerivativePlacement
open Catalog
set_option autoImplicit false

def classify (p : Person) (n r h : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (r≤39*n ∧ r+h=39*n)

theorem fallback (n r h : Nat) (x : classify «rabbi-yochanan-b-napacha» n r h) : h=39*n-r ∧ (h=0 ↔ r=39*n) := by
  unfold classify at *
  grind

theorem change (n r h s t : Nat) (x : classify «rabbi-yochanan-b-napacha» n r h) (y : classify «rabbi-yochanan-b-napacha» n s t) (k : r<s) : t<h ∧ s-r=h-t := by
  unfold classify at *
  grind

end Talmud.DerivativePlacement
