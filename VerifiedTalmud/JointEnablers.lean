import VerifiedTalmud.Catalog

namespace Talmud.JointEnablers
open Catalog
set_option autoImplicit false

def sale (p : Person) (s b t : Prop) := p=«abaye» ∧ ((t → s) ∧ (t → b))

theorem participants (s b t : Prop) (x : sale «abaye» s b t) (y : t) : s ∧ b := by
  unfold sale at *
  grind

theorem symmetry (s b t : Prop) (x : sale «abaye» s b t) : sale «abaye» b s t ∧ (¬s ∨ ¬b → ¬t) := by
  unfold sale at *
  grind

end Talmud.JointEnablers
