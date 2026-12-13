import VerifiedTalmud.Catalog

namespace Talmud.PriorSpoils
open Catalog
set_option autoImplicit false

def reading (p : Person) (b a r : Prop) := p=«king-david» ∧ (b ∧ ¬a ∧ r)

theorem inference (b a r : Prop) (h : reading «king-david» b a r) : ¬(b → a) ∧ ¬(r → a) := by
  unfold reading at *
  grind

theorem distinguish (b a r : Prop) (h : reading «king-david» b a r) (u : Prop) (x : u → a) : ¬u ∧ ¬(b ∧ r → u) := by
  unfold reading at *
  grind

end Talmud.PriorSpoils
