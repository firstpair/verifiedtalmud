import VerifiedTalmud.Catalog

namespace Talmud.SwimmingDuty
open Catalog
set_option autoImplicit false

def complete (p : Person) (b s : Prop) := p=«rabbi-akiva» ∧ (b ∧ s)

theorem extension (b s : Prop) : (b ∧ ¬complete «rabbi-akiva» b s) ↔ b ∧ ¬s := by
  unfold complete at *
  grind

theorem independent (b s : Prop) (h : ¬b) : ¬complete «rabbi-akiva» b s ∧ ¬complete «rabbi-akiva» b (¬s) := by
  unfold complete at *
  grind

end Talmud.SwimmingDuty
