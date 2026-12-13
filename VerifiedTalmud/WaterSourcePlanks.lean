import VerifiedTalmud.Catalog

namespace Talmud.WaterSourcePlanks
open Catalog
set_option autoImplicit false

def planks (p : Person) (common spring : Prop) :=
  (p = «rabbi-akiva» ∧ (common ∨ spring)) ∨
  (p = «rabbi-yehudah-b-bava» ∧ common ∧ spring)

theorem contrast (a b : Prop) :
    planks «rabbi-akiva» a b ∧ ¬planks «rabbi-yehudah-b-bava» a b ↔ ¬(a ↔ b) := by
  unfold planks
  have h : «rabbi-akiva» ≠ «rabbi-yehudah-b-bava» := by decide
  grind

theorem implication (a b : Prop) :
    planks «rabbi-yehudah-b-bava» a b → planks «rabbi-akiva» a b := by
  unfold planks
  have h : «rabbi-akiva» ≠ «rabbi-yehudah-b-bava» := by decide
  grind

end Talmud.WaterSourcePlanks
