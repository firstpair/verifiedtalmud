import VerifiedTalmud.Catalog

namespace Talmud.CollateralAnalogyScope
open Catalog
set_option autoImplicit false

def reply (p : Person) (c a t : Prop) := p=«abaye» ∧ ((t → c) ∧ (c → a))

theorem scope (c a t : Prop) (x : reply «abaye» c a t) (k : ¬a) : ¬t ∧ ¬c := by
  unfold reply at *
  grind

theorem nondecision (c a : Prop) : reply «abaye» c a False ↔ (c → a) := by
  unfold reply at *
  grind

end Talmud.CollateralAnalogyScope
