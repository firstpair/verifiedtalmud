import VerifiedTalmud.Catalog

namespace Talmud.FoodDefinition
open Catalog
set_option autoImplicit false

def food (p : Person) (e f : Prop) := p=«shimon-bar-yochai» ∧ ((e → f) ∧ (¬e → ¬f))

theorem exclusion (e f b : Prop) (h : food «shimon-bar-yochai» e f) (k : b → ¬e) : b → ¬f := by
  unfold food at *
  grind

theorem limit (e f b : Prop) (h : food «shimon-bar-yochai» e f) (k : b → ¬e) (x : f) : e ∧ ¬b := by
  unfold food at *
  grind

end Talmud.FoodDefinition
