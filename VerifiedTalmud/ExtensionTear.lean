import VerifiedTalmud.Catalog

namespace Talmud.ExtensionTear
open Catalog
set_option autoImplicit false

def adopted (p : Person) (i e : Nat) := p=«ulla» ∧ 4≤i ∧ 0<e

theorem less (i e : Nat) : (adopted «ulla» i e ∧ ¬(4≤i ∧ 3≤e)) ↔ 4≤i ∧ 1≤e ∧ e≤2 := by
  unfold adopted at *
  grind

theorem more (i e : Nat) : ((3≤i ∧ 0<e) ∧ ¬adopted «ulla» i e) ↔ i=3 ∧ 0<e := by
  unfold adopted at *
  grind

end Talmud.ExtensionTear
