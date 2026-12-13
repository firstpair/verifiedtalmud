import VerifiedTalmud.Catalog

namespace Talmud.OpeningAfterConversion
open Catalog
set_option autoImplicit false

def first (p : Person) (_c j : Prop) := p=«rabbi-yose-hagelili» ∧ (¬j)

theorem post (c j : Prop) (x : ¬j) : (first «rabbi-yose-hagelili» c j ∧ ¬(¬c ∧ ¬j)) ↔ c := by
  unfold first at *
  grind

theorem prior (c j : Prop) : (¬ first «rabbi-yose-hagelili» c j ∧ ¬(¬c ∧ ¬j)) ↔ j := by
  unfold first at *
  grind

end Talmud.OpeningAfterConversion
