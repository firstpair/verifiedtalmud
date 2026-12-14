import VerifiedTalmud.Catalog

namespace Talmud.DistinctNazirFormula
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 1:1:5.
MODELING: Restrict to the proposed readings. The previous clause absorbs the bare version and the other formula absorbs the hair gesture reading. Do not turn elimination into linguistic proof. -/

def options (bare : Prop) (hair : Prop) (comparison : Prop) := bare ∨ hair ∨ comparison

def novel (bare : Prop) (hair : Prop) (newCase : Prop) := newCase → ¬bare ∧ ¬hair

theorem remainingOption (bare : Prop) (hair : Prop) (comparison : Prop) (newCase : Prop) : options bare hair comparison → novel bare hair newCase → newCase → comparison := by
  unfold options novel at *
  grind

theorem exhaustivenessMatters (bare : Prop) (hair : Prop) (comparison : Prop) (newCase : Prop) : novel bare hair newCase → newCase → ¬comparison → ¬options bare hair comparison := by
  unfold options novel at *
  grind

end Talmud.DistinctNazirFormula
