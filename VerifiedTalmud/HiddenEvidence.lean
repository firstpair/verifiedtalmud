import VerifiedTalmud.Catalog

namespace Talmud.HiddenEvidence
open Catalog
set_option autoImplicit false

def allowed (p : Person) (e f : Prop) := (p=«rabbi-akiva» ∧ ¬e) ∨ (p=«rabbi-yohanan-b-nuri» ∧ ¬f)

theorem case (e f : Prop) : (allowed «rabbi-akiva» e f ∧ ¬allowed «rabbi-yohanan-b-nuri» e f) ↔ ¬e ∧ f := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold allowed at *
  grind

theorem agreement (e f : Prop) : (allowed «rabbi-akiva» e f ↔ allowed «rabbi-yohanan-b-nuri» e f) ↔ (e ↔ f) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold allowed at *
  grind

end Talmud.HiddenEvidence
