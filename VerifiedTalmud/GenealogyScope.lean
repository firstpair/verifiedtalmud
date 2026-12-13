import VerifiedTalmud.Catalog

namespace Talmud.GenealogyScope
open Catalog

/- SOURCE: Yevamot 49a:1–2.
MODELING: Compare Akiva's broader prohibition class with Joshua's judicial class. Treat the genealogical example as lying in both, so supporting evidence need not distinguish them. -/

def genealogyScope (p : Person) (prohibition : Prop) (judicial : Prop) :=
 (p=Person.akiva ∧ (prohibition)) ∨ (p=«rabbi-yehoshua-b-hananyah» ∧ (judicial))

theorem contrast (prohibition : Prop) (judicial : Prop) : (judicial → prohibition) → genealogyScope «rabbi-yehoshua-b-hananyah» prohibition judicial → genealogyScope Person.akiva prohibition judicial := by
  have ne : Person.akiva ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold genealogyScope; grind

theorem intersection (prohibition : Prop) (judicial : Prop) : genealogyScope Person.akiva prohibition judicial ∧ ¬genealogyScope «rabbi-yehoshua-b-hananyah» prohibition judicial ↔ prohibition ∧ ¬judicial := by
  have ne : Person.akiva ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold genealogyScope; grind

end Talmud.GenealogyScope
