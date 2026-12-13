import VerifiedTalmud.Catalog

namespace Talmud.MinuteMaterials
open Catalog
set_option autoImplicit false

def added (p : Person) (n : Nat) (u : Prop) := p=«rabbi-yehudah-b-ilai» ∧ 0<n ∧ u

theorem split (a b : Nat) (u : Prop) : added «rabbi-yehudah-b-ilai» (a+b) u ↔ added «rabbi-yehudah-b-ilai» a u ∨ added «rabbi-yehudah-b-ilai» b u := by
  unfold added at *
  grind

theorem difference (n q : Nat) (u : Prop) (x : added «rabbi-yehudah-b-ilai» n u) : (¬(q≤n) ∧ q≤n+1) ↔ q=n+1 ∧ 1<q ∧ u := by
  unfold added at *
  grind

end Talmud.MinuteMaterials
