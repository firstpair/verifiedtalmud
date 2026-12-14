import VerifiedTalmud.Catalog

namespace Talmud.ReadingVersusTracing
open Catalog
set_option autoImplicit false

def restriction (p : Person) (d r a : Prop) := p=«rav-gamda» ∧ ((a ↔ d ∨ r))

theorem scope (d r a : Prop) (x : restriction «rav-gamda» d r a) : (a ∧ ¬d ↔ r ∧ ¬d) := by
  unfold restriction at *
  grind

theorem difference (d a b : Prop) (x : restriction «rav-gamda» d True a) (y : restriction «rav-gamda» d False b) : (a≠b ↔ ¬d) ∧ (b → a) := by
  unfold restriction at *
  grind

end Talmud.ReadingVersusTracing
