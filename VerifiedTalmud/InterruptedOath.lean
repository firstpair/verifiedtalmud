import VerifiedTalmud.Catalog

namespace Talmud.InterruptedOath
open Catalog

/- SOURCE: Nedarim 17b:4–6.
MODELING: Huna rejects Rabbah’s extension of the combined oath to figs through grapes. Analyze Rabbah's combined violation only when the first accounting has not separated the acts. -/

def interruptedOath (p : Person) (figs : Prop) (grapes : Prop) (intervening : Prop) := p=«rabbah-b-nachmani» ∧ (figs ∧ grapes ∧ ¬intervening)

theorem criterion (figs : Prop) (grapes : Prop) : interruptedOath «rabbah-b-nachmani» figs grapes False ∧ ¬interruptedOath «rabbah-b-nachmani» figs grapes True ↔ figs ∧ grapes := by
  unfold interruptedOath at *
  grind

theorem consequence (figs : Prop) (intervening : Prop) : interruptedOath «rabbah-b-nachmani» figs True intervening ↔ figs ∧ ¬intervening := by
  unfold interruptedOath at *
  grind

end Talmud.InterruptedOath
