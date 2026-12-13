import VerifiedTalmud.Catalog

namespace Talmud.RingDespair
open Catalog
set_option autoImplicit false

def expectation (p : Person) (d r w : Prop) := p=«abaye» ∧ ((w ↔ d ∨ r))

theorem resale (d r w : Prop) (x : expectation «abaye» d r w) (y : ¬d) : (w ↔ r) ∧ (¬w ↔ ¬r) := by
  unfold expectation at *
  grind

theorem foreclose (d r w : Prop) (h : expectation «abaye» d r w) (x : ¬w) : ¬d ∧ ¬r ∧ ¬expectation «abaye» d r True := by
  unfold expectation at *
  grind

end Talmud.RingDespair
