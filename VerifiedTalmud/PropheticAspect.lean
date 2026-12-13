import VerifiedTalmud.Catalog

namespace Talmud.PropheticAspect
open Catalog
set_option autoImplicit false

def contrast (p : Person) (t e r : Nat) := p=«eldad-and-medad» ∧ (e<t ∧ t≤r)

theorem duration (t e r : Nat) (h : contrast «eldad-and-medad» t e r) : e<r ∧ e+1≤r := by
  unfold contrast at *
  grind

theorem observation (t e r : Nat) (h : contrast «eldad-and-medad» t e r) (u : Nat) (k : t≤u) : contrast «eldad-and-medad» u e r ↔ u≤r := by
  unfold contrast at *
  grind

end Talmud.PropheticAspect
