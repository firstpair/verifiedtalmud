import VerifiedTalmud.Catalog

namespace Talmud.AbayeReliance
open Catalog
set_option autoImplicit false

def reliance (p : Person) (r u : Prop) := p=«rava» ∧ (r ∧ u)

theorem competing (r u : Prop) : (¬ reliance «rava» r u ∧ (reliance «rava» True u ∨ reliance «rava» r True)) ↔ ¬(r ↔ u) := by
  unfold reliance at *
  grind

theorem transfer (r u : Prop) : (reliance «rava» r True ∧ ¬ reliance «rava» r u) ↔ r ∧ ¬u := by
  unfold reliance at *
  grind

end Talmud.AbayeReliance
