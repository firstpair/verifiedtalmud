import VerifiedTalmud.Catalog

namespace Talmud.TripleExclusion
open Catalog
set_option autoImplicit false

def reliance (p : Person) (s c l : Prop) := p=«rebbi-mattaniah» ∧ (¬(s ↔ c) ∧ (l ↔ s))

theorem classification (s c l : Prop) (x : reliance «rebbi-mattaniah» s c l) : (¬l ↔ c) ∧ ¬(c ∧ l) := by
  unfold reliance at *
  grind

theorem movement (s c : Prop) : (reliance «rebbi-mattaniah» s c True ∨ reliance «rebbi-mattaniah» s c False) ↔ ¬(s ↔ c) := by
  unfold reliance at *
  grind

end Talmud.TripleExclusion
