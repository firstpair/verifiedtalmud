import VerifiedTalmud.Catalog

namespace Talmud.JeroboamFear
open Catalog
set_option autoImplicit false

def forecast (p : Person) (j l k : Prop) := p=«yerovam-(son-of-nebat)» ∧ ((j → l) ∧ (l → k))

theorem inference (j l k : Prop) (x : forecast «yerovam-(son-of-nebat)» j l k) : (j → k) ∧ (¬k → ¬l ∧ ¬j) := by
  unfold forecast at *
  grind

theorem inverse : forecast «yerovam-(son-of-nebat)» False True True ∧ forecast «yerovam-(son-of-nebat)» False False False := by
  unfold forecast at *
  grind

end Talmud.JeroboamFear
