import VerifiedTalmud.Catalog

namespace Talmud.MonaReports
open Catalog
set_option autoImplicit false

def reports (p : Person) (b r s : Prop) := p=«rav-yosef-b-chiyya» ∧ ((r ↔ ¬b) ∧ (s ↔ b))

theorem choose (b r s : Prop) (h : reports «rav-yosef-b-chiyya» b r s) (x : s) : b ∧ ¬r := by
  unfold reports at *
  grind

theorem stable (b r s : Prop) (h : reports «rav-yosef-b-chiyya» b r s) : reports «rav-yosef-b-chiyya» (¬b) s r ∧ ¬(r ↔ s) := by
  unfold reports at *
  grind

end Talmud.MonaReports
