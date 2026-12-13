import VerifiedTalmud.Catalog

namespace Talmud.FestivalAcquisition
open Catalog
set_option autoImplicit false

def objection (p : Person) (f b o : Prop) := p=«rav» ∧ ((f → b ∧ o) ∧ b ∧ ¬o)

theorem reject (f b o : Prop) (h : objection «rav» f b o) : ¬f := by
  unfold objection at *
  grind

theorem separate (b o : Prop) (h : objection «rav» False b o) : (b ↔ ¬o) ∧ ¬objection «rav» True b o := by
  unfold objection at *
  grind

end Talmud.FestivalAcquisition
