import VerifiedTalmud.Catalog

namespace Talmud.BarrelCircumstances
open Catalog
set_option autoImplicit false

def restriction (p : Person) (o w r : Prop) := p=«abaye» ∧ (r ↔ o ∧ ¬w)

theorem comparison (o a b : Prop) (x : restriction «abaye» o False a) (y : restriction «abaye» o True b) : (¬(a ↔ b) ↔ o) ∧ (b → a) := by
  unfold restriction at *
  grind

theorem diagnose (o w r : Prop) (x : restriction «abaye» o w r) (h : ¬r) : (o → w) ∧ restriction «abaye» False False r := by
  unfold restriction at *
  grind

end Talmud.BarrelCircumstances
