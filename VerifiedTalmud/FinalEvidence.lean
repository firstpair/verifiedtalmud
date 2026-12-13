import VerifiedTalmud.Catalog

namespace Talmud.FinalEvidence
open Catalog
set_option autoImplicit false

def reports (p : Person) (e g t u v : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((u ↔ ¬e) ∧ (v ↔ ¬(e ∨ g ∨ t)))

theorem difference (e g t u v : Prop) (h : reports «rabbi-yochanan-b-napacha» e g t u v) : (u ∧ ¬v) ↔ (¬e ∧ (g ∨ t)) := by
  unfold reports at *
  grind

theorem asymmetric (e g t u v : Prop) (h : reports «rabbi-yochanan-b-napacha» e g t u v) : (v → u) ∧ ((¬u ∧ ¬v) ↔ e) := by
  unfold reports at *
  grind

end Talmud.FinalEvidence
