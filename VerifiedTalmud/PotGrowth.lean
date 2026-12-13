import VerifiedTalmud.Catalog

namespace Talmud.PotGrowth
open Catalog
set_option autoImplicit false

def question (p : Person) (i h : Prop) := p=«abaye» ∧ i ∧ h

theorem reach (i h : Prop) (a : i) : ¬question «abaye» i h ↔ ¬h := by
  unfold question at *
  grind

theorem independent (i : Prop) : question «abaye» i True ∧ ¬question «abaye» i False ↔ i := by
  unfold question at *
  grind

end Talmud.PotGrowth
