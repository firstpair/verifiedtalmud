import VerifiedTalmud.Catalog

namespace Talmud.TwoWageRules
open Catalog
set_option autoImplicit false

def duties (p : Person) (r d n : Prop) := p=«rava» ∧ (d ∧ (n ↔ ¬r))

theorem diagnose (r d n : Prop) (x : duties «rava» r d n) : ((d ∧ ¬n) ↔ r) ∧ (n → d) := by
  unfold duties at *
  grind

theorem comparison (r d n u e f : Prop) (x : duties «rava» r d n) (y : duties «rava» u e f) : (d ↔ e) ∧ ((r ↔ u) ↔ (n ↔ f)) := by
  unfold duties at *
  grind

end Talmud.TwoWageRules
