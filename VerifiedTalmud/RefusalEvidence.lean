import VerifiedTalmud.Catalog

namespace Talmud.RefusalEvidence
open Catalog
set_option autoImplicit false

def scope (p : Person) (b m : Prop) := p=«rabi» ∧ (b ∨ m)

theorem insufficient (b : Prop) : (scope «rabi» b True ∧ scope «rabi» b False) ↔ b := by
  unfold scope at *
  grind

theorem condition (b m : Prop) (x : scope «rabi» b m) (a : ¬b) : m ∧ ¬scope «rabi» b False := by
  unfold scope at *
  grind

end Talmud.RefusalEvidence
