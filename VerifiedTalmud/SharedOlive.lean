import VerifiedTalmud.Catalog

namespace Talmud.SharedOlive
open Catalog
set_option autoImplicit false

def aggregate (p : Person) (u a b : Nat) := p=«rav-ashi» ∧ u≤a+b

theorem split (u a b : Nat) (x : a+b=u) : (aggregate «rav-ashi» u a b ∧ a<u ∧ b<u) ↔ 0<a ∧ 0<b := by
  unfold aggregate at *
  grind

theorem half (u a b : Nat) (x : aggregate «rav-ashi» u a b) : u≤2*a ∨ u≤2*b := by
  unfold aggregate at *
  grind

end Talmud.SharedOlive
