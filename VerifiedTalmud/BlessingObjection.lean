import VerifiedTalmud.Catalog

namespace Talmud.BlessingObjection
open Catalog
set_option autoImplicit false

def challenge (p : Person) (v b : Prop) := p=«rav» ∧ (v ∧ b)

theorem attribution (v b : Prop) : (challenge «rav» v b ∧ ¬ challenge «rav» False b) ↔ v ∧ b := by
  unfold challenge at *
  grind

theorem source (v : Prop) : (challenge «rav» v True ↔ challenge «rav» v False) ↔ ¬v := by
  unfold challenge at *
  grind

end Talmud.BlessingObjection
