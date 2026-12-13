import VerifiedTalmud.Catalog

namespace Talmud.MinimumRoof
open Catalog
set_option autoImplicit false

def shortage (p : Person) (m s a v : Nat) := p=«abaye» ∧ (s<m+a+v)

theorem joint (m s a v : Nat) (h : m≤s) : shortage «abaye» m s a v ↔ s-m<a+v := by
  unfold shortage at *
  grind

theorem combined (m s a v : Nat) (h : m≤s) (x : ¬ shortage «abaye» m s a 0) (y : ¬ shortage «abaye» m s 0 v) (z : shortage «abaye» m s a v) : 0<a ∧ 0<v ∧ a+v≤2*(s-m) := by
  unfold shortage at *
  grind

end Talmud.MinimumRoof
