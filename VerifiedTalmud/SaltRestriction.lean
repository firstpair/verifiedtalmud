import VerifiedTalmud.Catalog

namespace Talmud.SaltRestriction
open Catalog
set_option autoImplicit false

def bar (p : Person) (r d s : Prop) := p=«mar-b-rav-ashi» ∧ (r ∧ (d ∨ s))

theorem salt (r d s : Prop) : (bar «mar-b-rav-ashi» r d s ∧ ¬(r ∧ d)) ↔ r ∧ s ∧ ¬d := by
  unfold bar at *
  grind

theorem switch (r d s : Prop) (x : d ∨ s) : bar «mar-b-rav-ashi» r d s ∧ bar «mar-b-rav-ashi» r s d ↔ r := by
  unfold bar at *
  grind

end Talmud.SaltRestriction
