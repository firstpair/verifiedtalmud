import VerifiedTalmud.Catalog

namespace Talmud.FieldMinimum
open Catalog
set_option autoImplicit false

def floorMet (p : Person) (u v : Nat) := p=«rebbi-mana-b-tanhum» ∧ (0<u ∧ u≤v)

theorem shortfall (u v d : Nat) (s : v<u) : floorMet «rebbi-mana-b-tanhum» u (v+d) ↔ u-v≤d := by
  unfold floorMet at *
  grind

theorem aggregate (u a b : Nat) (h : 0<u) (s : ¬floorMet «rebbi-mana-b-tanhum» u a) (t : ¬floorMet «rebbi-mana-b-tanhum» u b) : floorMet «rebbi-mana-b-tanhum» u (a+b) ↔ u-b≤a ∧ a+b<2*u := by
  unfold floorMet at *
  grind

end Talmud.FieldMinimum
