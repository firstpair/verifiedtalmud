import VerifiedTalmud.Catalog

namespace Talmud.GarmentTear
open Catalog
set_option autoImplicit false

def repair (p : Person) (o t : Prop) := p=«rabbi-meir» ∧ o ∧ ¬t

theorem difference (o t : Prop) : ¬t ∧ ¬repair «rabbi-meir» o t ↔ ¬t ∧ ¬o := by
  unfold repair at *
  grind

theorem patch (o t : Prop) (h : repair «rabbi-meir» o t) : ¬repair «rabbi-meir» o True ∧ ¬repair «rabbi-meir» False t ∧ o := by
  unfold repair at *
  grind

end Talmud.GarmentTear
