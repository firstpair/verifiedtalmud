import VerifiedTalmud.Catalog

namespace Talmud.TaxRecourse
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:2:3.
MODELING: Compare Joshua ben Levi’s two stated exceptions with Rav’s general repayment principle. No decision on analogies to tax. -/

def restricted (p : Person) (seized : Prop) (annona : Prop) (poll : Prop) := p=«rabbi-yehoshua-b-levi» ∧ seized ∧ (annona ∨ poll)

def general (p : Person) (seized : Prop) := p=rav ∧ seized

theorem exactDisagreement (seized : Prop) (annona : Prop) (poll : Prop) : general rav seized ∧ ¬restricted «rabbi-yehoshua-b-levi» seized annona poll ↔ seized ∧ ¬annona ∧ ¬poll := by
  unfold restricted general at *
  grind

theorem extensionTest (seized : Prop) (annona : Prop) (poll : Prop) : restricted «rabbi-yehoshua-b-levi» seized annona poll → general rav seized ∧ restricted «rabbi-yehoshua-b-levi» seized True poll := by
  unfold restricted general at *
  grind

end Talmud.TaxRecourse
