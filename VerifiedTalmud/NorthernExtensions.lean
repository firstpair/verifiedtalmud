import VerifiedTalmud.Catalog

namespace Talmud.NorthernExtensions
open Catalog

/- SOURCE: Yoma 36a:2–3.
MODELING: Compare Yose son of Judah’s initial northern area with Judah HaNasi’s cumulative additions, including the intervening hall area. Inward space remains excluded from both. -/

def northernExtensions (p : Person) (base : Prop) (hall : Prop) (walks : Prop) (inward : Prop) :=
 (p=«rabbi-yose-b-yehudah» ∧ (base ∧ ¬inward)) ∨ (p=rabi ∧ ((base ∨ hall ∨ walks) ∧ ¬inward))

theorem contrast (base : Prop) (hall : Prop) (walks : Prop) (inward : Prop) : northernExtensions rabi base hall walks inward ∧ ¬northernExtensions «rabbi-yose-b-yehudah» base hall walks inward ↔ (hall ∨ walks) ∧ ¬inward ∧ ¬base := by
  have ne : «rabbi-yose-b-yehudah» ≠ rabi := by decide
  unfold northernExtensions; grind

theorem intersection (base : Prop) (hall : Prop) (walks : Prop) (inward : Prop) : northernExtensions «rabbi-yose-b-yehudah» base hall walks inward ∧ northernExtensions rabi base hall walks inward ↔ base ∧ ¬inward := by
  have ne : «rabbi-yose-b-yehudah» ≠ rabi := by decide
  unfold northernExtensions; grind

end Talmud.NorthernExtensions
