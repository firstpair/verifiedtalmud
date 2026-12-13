import VerifiedTalmud.Catalog

namespace Talmud.ContextualTinshemet
open Catalog
set_option autoImplicit false

def referent (p : Person) (b k : Prop) := p=«abaye» ∧ ((b ↔ k))

theorem distinct (x y : Prop) (h : referent «abaye» True x) (k : referent «abaye» False y) : ¬(x ↔ y) := by
  unfold referent at *
  grind

theorem reverseContext (b c x y : Prop) (h : referent «abaye» b x) (k : referent «abaye» c y) : (x ↔ y) ↔ (b ↔ c) := by
  unfold referent at *
  grind

end Talmud.ContextualTinshemet
