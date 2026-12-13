import VerifiedTalmud.Catalog

namespace Talmud.InterimWealth
open Catalog

/- SOURCE: Arakhin 17b:6.
MODELING: Test Judah’s addition against checking wealth only at vow and payment. Each input means wealthy at the given stage. -/

def ends (start : Prop) (finish : Prop) := start ∨ finish

def extended (p : Person) (start : Prop) (middle : Prop) (finish : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (start ∨ middle ∨ finish)

theorem additionalValuation (start : Prop) (middle : Prop) (finish : Prop) : extended «rabbi-yehudah-b-ilai» start middle finish ∧ ¬ends start finish ↔ middle ∧ ¬start ∧ ¬finish := by
  unfold ends extended at *
  grind

theorem boundaryStability (start : Prop) (finish : Prop) : ends start finish → extended «rabbi-yehudah-b-ilai» start False finish ∧ extended «rabbi-yehudah-b-ilai» start True finish := by
  unfold ends extended at *
  grind

end Talmud.InterimWealth
