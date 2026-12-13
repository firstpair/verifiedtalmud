import VerifiedTalmud.Catalog

namespace Talmud.KnowledgeDivision
open Catalog
set_option autoImplicit false

def classification (k u : Prop) := (u ↔ ¬k)

theorem intent (a b : Prop) : (classification a True ∧ classification b True) ↔ ¬(a ∨ b) := by
  unfold classification at *
  grind

theorem inadequate (a b u v : Prop) (x : classification a u) (y : classification b v) : ((u ↔ v) ↔ (a ↔ b)) ∧ ((u ∧ ¬v) ↔ ¬a ∧ b) := by
  unfold classification at *
  grind

end Talmud.KnowledgeDivision
