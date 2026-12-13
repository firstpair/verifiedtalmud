import VerifiedTalmud.Catalog

namespace Talmud.ProtestVintage
open Catalog
set_option autoImplicit false

def award (p : Person) (t v d : Prop) := p=«rav-yosef-b-chiyya» ∧ (t → d ∧ ¬v) ∧ (¬t → v)

theorem alternative (t v d : Prop) (h : award «rav-yosef-b-chiyya» t v d) : ¬v → t ∧ d := by
  unfold award at *
  grind

theorem detect (t v d : Prop) (h : award «rav-yosef-b-chiyya» t v d) : (d ∧ v → ¬t) ∧ (¬d → v) := by
  unfold award at *
  grind

end Talmud.ProtestVintage
