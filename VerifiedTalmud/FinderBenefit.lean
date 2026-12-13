import VerifiedTalmud.Catalog

namespace Talmud.FinderBenefit
open Catalog
set_option autoImplicit false

def objection (p : Person) (r f : Prop) := p=«rav-yosef-b-chiyya» ∧ r ∧ f

theorem rarity (r f : Prop) (a : r) : ¬objection «rav-yosef-b-chiyya» r f ↔ ¬f := by
  unfold objection at *
  grind

theorem reverse (r f : Prop) (h : objection «rav-yosef-b-chiyya» r f) : r ∧ ¬objection «rav-yosef-b-chiyya» (¬r) f ∧ ¬objection «rav-yosef-b-chiyya» r False := by
  unfold objection at *
  grind

end Talmud.FinderBenefit
