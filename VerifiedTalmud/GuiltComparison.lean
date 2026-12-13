import VerifiedTalmud.Catalog

namespace Talmud.GuiltComparison
open Catalog
set_option autoImplicit false

def blocked (p : Person) (b w : Prop) := p=«abaye» ∧ (b ∧ w)

theorem both (b : Prop) : (blocked «abaye» b True ∧ ¬blocked «abaye» b False) ↔ b := by
  unfold blocked at *
  grind

theorem separate (b w : Prop) (x : blocked «abaye» b w) : ¬blocked «abaye» b (¬w) ∧ ¬blocked «abaye» (¬b) w := by
  unfold blocked at *
  grind

end Talmud.GuiltComparison
