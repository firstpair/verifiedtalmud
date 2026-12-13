import VerifiedTalmud.Catalog

namespace Talmud.WickMotive
open Catalog
set_option autoImplicit false

def liable (p : Person) (s w : Prop) := p=«rabbi-yose-b-chalafta» ∧ (s ∧ w)

theorem diagnose (s w : Prop) : (s ∧ ¬ liable «rabbi-yose-b-chalafta» s w) ↔ s ∧ ¬w := by
  unfold liable at *
  grind

theorem scope (s w : Prop) (x : liable «rabbi-yose-b-chalafta» s w) : ¬ liable «rabbi-yose-b-chalafta» s (¬w) ∧ ¬ liable «rabbi-yose-b-chalafta» (¬s) w ∧ (s ↔ w) := by
  unfold liable at *
  grind

end Talmud.WickMotive
