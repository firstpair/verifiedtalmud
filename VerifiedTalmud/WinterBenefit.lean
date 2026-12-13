import VerifiedTalmud.Catalog

namespace Talmud.WinterBenefit
open Catalog

/- SOURCE: Nedarim 41b:5–6.
MODELING: Under Judah’s restriction in a vow of no benefit distinguish sleeping and reclining. For a combined visit model the bath and bed conditions cumulatively without extending the blanket rule to all contact. -/

def allowed (p : Person) (large sleep winter : Prop) :=
 p=«rabbi-yehudah-b-ilai» ∧ large ∧ (sleep → ¬winter)

theorem summerOnly (l s : Prop) : allowed «rabbi-yehudah-b-ilai» l s False ∧ ¬allowed «rabbi-yehudah-b-ilai» l s True ↔ l ∧ s := by
  unfold allowed at *
  grind

theorem contrast (l w : Prop) : allowed «rabbi-yehudah-b-ilai» l False w ∧ ¬allowed «rabbi-yehudah-b-ilai» l True w ↔ l ∧ w := by
  unfold allowed at *
  grind

end Talmud.WinterBenefit
