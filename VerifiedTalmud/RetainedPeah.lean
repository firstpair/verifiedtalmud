import VerifiedTalmud.Catalog

namespace Talmud.RetainedPeah
open Catalog
set_option autoImplicit false

def units (p : Person) (r : Prop) (n u : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ((r ∧ u=1) ∨ (¬r ∧ u=n))

theorem detect (r : Prop) (n u : Nat) (x : units «rabbi-yehudah-b-ilai» r n u) (h : 1<n) : (u<n ↔ r) ∧ (u=1 ↔ r) := by
  unfold units at *
  grind

theorem sensitivity (r : Prop) (n u v k : Nat) (x : units «rabbi-yehudah-b-ilai» r n u) (y : units «rabbi-yehudah-b-ilai» r (n+k) v) : v=u ∨ v=u+k ∧ ¬r := by
  unfold units at *
  grind

end Talmud.RetainedPeah
