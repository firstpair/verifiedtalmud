import VerifiedTalmud.Catalog

namespace Talmud.StudentSilence
open Catalog
set_option autoImplicit false

def scope (p : Person) (a b : Prop) := p=«rabbi-yehoshua-b-korha» ∧ (a ∧ b)

theorem secure (a b : Prop) (h : scope «rabbi-yehoshua-b-korha» a b) : (a ∨ b) ∧ ¬(¬a ∨ ¬b) := by
  unfold scope at *
  grind

theorem wider (a b : Prop) : ((a ∨ b) ∧ ¬scope «rabbi-yehoshua-b-korha» a b) ↔ ((a ∧ ¬b) ∨ (b ∧ ¬a)) := by
  unfold scope at *
  grind

end Talmud.StudentSilence
