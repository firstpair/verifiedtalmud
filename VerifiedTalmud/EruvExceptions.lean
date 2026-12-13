import VerifiedTalmud.Catalog

namespace Talmud.EruvExceptions
open Catalog

/- SOURCE: Eruvin 85b:11–14.
MODELING: Use the two implications attributed to Judah son of Samuel bar Sheilat with their stated exceptions. Harmless means residence imposes no restriction. -/

def rules (harmless : Prop) (gate : Prop) (air : Prop) (eruv : Prop) (merger : Prop) := (harmless ∧ ¬gate → ¬eruv) ∧ (¬eruv ∧ ¬air → merger)

theorem compositeConsequence (harmless : Prop) (gate : Prop) (air : Prop) (eruv : Prop) (merger : Prop) : rules harmless gate air eruv merger → harmless → ¬gate → ¬air → merger ∧ ¬eruv := by
  unfold rules at *
  grind

theorem exceptionRecovery (harmless : Prop) (gate : Prop) (air : Prop) (eruv : Prop) (merger : Prop) : rules harmless gate air eruv merger → harmless → ¬merger → (eruv → gate) ∧ (¬eruv → air) := by
  unfold rules at *
  grind

end Talmud.EruvExceptions
