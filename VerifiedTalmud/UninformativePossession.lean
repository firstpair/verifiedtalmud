import VerifiedTalmud.Catalog

namespace Talmud.UninformativePossession
open Catalog

/- SOURCE: Bava Batra 36a:7–8.
MODELING: Combine Nahman's three disqualifying situations, using exilarch to cover either direction of the household comparison. Do not turn absence of these objections into title. -/

def rules (p : Person) (fissured : Prop) (breakEven : Prop) (exilarch : Prop) (presumption : Prop) := p=«rav-nachman-b-yaakov» ∧ (fissured → ¬presumption) ∧ (breakEven → ¬presumption) ∧ (exilarch → ¬presumption)

theorem necessaryExclusions (fissured : Prop) (breakEven : Prop) (exilarch : Prop) (presumption : Prop) : rules «rav-nachman-b-yaakov» fissured breakEven exilarch presumption → presumption → ¬(fissured ∨ breakEven ∨ exilarch) := by
  unfold rules at *
  grind

theorem remainingFreedom (fissured : Prop) (breakEven : Prop) (exilarch : Prop) : rules «rav-nachman-b-yaakov» fissured breakEven exilarch True ∧ rules «rav-nachman-b-yaakov» fissured breakEven exilarch False ↔ ¬fissured ∧ ¬breakEven ∧ ¬exilarch := by
  unfold rules at *
  grind

end Talmud.UninformativePossession
