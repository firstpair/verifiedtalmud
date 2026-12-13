import VerifiedTalmud.Catalog

namespace Talmud.CompetingGloss
open Catalog
set_option autoImplicit false

def gloss (p : Person) (j v : Prop) := p=«rav-yosef-b-chiyya» ∧ (j ↔ ¬v)

theorem swap (j v : Prop) (a : gloss «rav-yosef-b-chiyya» j v) : gloss «rav-yosef-b-chiyya» v j ∧ ¬gloss «rav-yosef-b-chiyya» j j := by
  unfold gloss at *
  grind

theorem recover (j v w : Prop) (a : gloss «rav-yosef-b-chiyya» j v) (b : gloss «rav-yosef-b-chiyya» j w) : (v ↔ w) ∧ (¬v ↔ j) := by
  unfold gloss at *
  grind

end Talmud.CompetingGloss
