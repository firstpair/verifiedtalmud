import VerifiedTalmud.Catalog

namespace Talmud.CollectorLimits
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (v a c : Prop) := p=«shmuel-(amora)» ∧ (v ∧ ¬c ∨ ¬v ∧ ¬a)

theorem split (a c : Prop) : (exceptional «shmuel-(amora)» True a c ∧ ¬ exceptional «shmuel-(amora)» False a c) ↔ a ∧ ¬c := by
  unfold exceptional at *
  grind

theorem convergence (a c : Prop) : (exceptional «shmuel-(amora)» True a c ↔ exceptional «shmuel-(amora)» False a c) ↔ (a ↔ c) := by
  unfold exceptional at *
  grind

end Talmud.CollectorLimits
