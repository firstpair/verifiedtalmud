import VerifiedTalmud.Catalog

namespace Talmud.PoorTitheNaming
open Catalog
set_option autoImplicit false

def reading (p : Person) (e b d : Prop) := p=«rav-yosef-b-chiyya» ∧ (e ↔ b) ∧ (e → ¬d)

theorem separation (e f d g : Prop) (x : reading «rav-yosef-b-chiyya» e True d) (y : reading «rav-yosef-b-chiyya» f False g) : e ∧ ¬f ∧ ¬d := by
  unfold reading at *
  grind

theorem silence (e : Prop) : reading «rav-yosef-b-chiyya» e False True ∧ reading «rav-yosef-b-chiyya» e False False ↔ ¬e := by
  unfold reading at *
  grind

end Talmud.PoorTitheNaming
