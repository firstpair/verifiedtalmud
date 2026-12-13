import VerifiedTalmud.Catalog

namespace Talmud.QualifiedOwner
open Catalog

/- SOURCE: Jerusalem Talmud Peah 4:6:2.
MODELING: Restrict Joshua ben Levi's distinction to the two ownership classes described. The report settles acquisition through the poor owner's eligibility. Rich ownership is the case disputed. -/

def account (p : Person) (poor : Prop) (eligible : Prop) (acquired : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (poor → eligible) ∧ (poor ∧ eligible → acquired)

theorem negativeResult (poor : Prop) (eligible : Prop) (acquired : Prop) : account «rabbi-yehoshua-b-levi» poor eligible acquired → ¬acquired → ¬poor := by
  unfold account at *
  grind

theorem roomForDisagreement (poor : Prop) (eligible : Prop) : account «rabbi-yehoshua-b-levi» poor eligible True ∧ account «rabbi-yehoshua-b-levi» poor eligible False ↔ ¬poor := by
  unfold account at *
  grind

end Talmud.QualifiedOwner
