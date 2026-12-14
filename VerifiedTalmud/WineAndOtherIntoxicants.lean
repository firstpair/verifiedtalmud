import VerifiedTalmud.Catalog

namespace Talmud.WineAndOtherIntoxicants
open Catalog
set_option autoImplicit false

def conditions (p : Person) (i w d : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((i ∨ w → ¬d))

theorem necessary (i w d : Prop) (h : conditions «rabbi-eliezer-b-hyrcanus» i w d) (k : d) : ¬i ∧ ¬w := by
  unfold conditions at *
  grind

theorem limit (i w : Prop) : (conditions «rabbi-eliezer-b-hyrcanus» i w True ∧ conditions «rabbi-eliezer-b-hyrcanus» i w False ↔ ¬i ∧ ¬w) := by
  unfold conditions at *
  grind

end Talmud.WineAndOtherIntoxicants
