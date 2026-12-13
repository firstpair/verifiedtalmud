import VerifiedTalmud.Catalog

namespace Talmud.ReportEndorsement
open Catalog
set_option autoImplicit false

def distinction (p : Person) (s j a : Prop) := p=«rav-yosef-b-chiyya» ∧ (s ∧ j ∧ (a → ¬j))

theorem reconcile (s j a : Prop) (x : distinction «rav-yosef-b-chiyya» s j a) : ¬a ∧ ¬(s → a) := by
  unfold distinction at *
  grind

theorem attribution (a : Prop) : distinction «rav-yosef-b-chiyya» True True a ↔ ¬a := by
  unfold distinction at *
  grind

end Talmud.ReportEndorsement
