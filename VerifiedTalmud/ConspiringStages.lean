import VerifiedTalmud.Catalog

namespace Talmud.ConspiringStages
open Catalog
set_option autoImplicit false

def fine (p : Person) (a w : Prop) := p=«rav» ∧ w ∧ ¬a

theorem contrast (a w : Prop) : w ∧ ¬fine «rav» a w ↔ w ∧ a := by
  unfold fine at *
  grind

theorem more (a w : Prop) (h : ¬fine «rav» a w) : fine «rav» a True ↔ ¬a ∧ ¬w := by
  unfold fine at *
  grind

end Talmud.ConspiringStages
