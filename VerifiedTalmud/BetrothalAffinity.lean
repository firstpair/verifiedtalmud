import VerifiedTalmud.Catalog

namespace Talmud.BetrothalAffinity
open Catalog
set_option autoImplicit false

def contrast (p : Person) (k a : Prop) := p=«ulla» ∧ (¬k ∧ a)

theorem inference (k a : Prop) (x : contrast «ulla» k a) : ¬(¬k → ¬a) ∧ ¬(a → k) := by
  unfold contrast at *
  grind

theorem direction (k a g l : Prop) (h : contrast «ulla» k a) (t : g → ¬a) (u : l → ¬a) : ¬g ∧ ¬l := by
  unfold contrast at *
  grind

end Talmud.BetrothalAffinity
