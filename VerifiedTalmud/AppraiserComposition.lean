import VerifiedTalmud.Catalog

namespace Talmud.AppraiserComposition
open Catalog
set_option autoImplicit false

def validPanel (p : Person) (n t : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (0<t ∧ t≤n)

theorem removal (n t : Nat) (x : validPanel «rabbi-yehudah-b-ilai» n t) : (validPanel «rabbi-yehudah-b-ilai» (n-1) (t-1) ↔ 1<t) := by
  unfold validPanel at *
  grind

theorem replacement (n t : Nat) (x : validPanel «rabbi-yehudah-b-ilai» n t) : (validPanel «rabbi-yehudah-b-ilai» n (t-1) ↔ validPanel «rabbi-yehudah-b-ilai» (n-1) (t-1)) ∧ validPanel «rabbi-yehudah-b-ilai» (n+1) t := by
  unfold validPanel at *
  grind

end Talmud.AppraiserComposition
