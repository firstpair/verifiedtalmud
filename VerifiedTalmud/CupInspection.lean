import VerifiedTalmud.Catalog

namespace Talmud.CupInspection
open Catalog
set_option autoImplicit false

def rationale (p : Person) (b c s : Prop) := p=«rabbi-chiyya» ∧ ((b ∧ c) ∨ (¬b ∧ s))

theorem leaf (b : Prop) : (rationale «rabbi-chiyya» b True True ∧ rationale «rabbi-chiyya» b False True) ↔ ¬b := by
  unfold rationale at *
  grind

theorem agreement (c s : Prop) : (rationale «rabbi-chiyya» True c s ↔ rationale «rabbi-chiyya» False c s) ↔ (c ↔ s) := by
  unfold rationale at *
  grind

end Talmud.CupInspection
