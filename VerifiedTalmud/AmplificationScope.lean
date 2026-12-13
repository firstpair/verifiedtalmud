import VerifiedTalmud.Catalog

namespace Talmud.AmplificationScope
open Catalog

/- SOURCE: Bava Kamma 63a:6–10.
MODELING: Distinguish the lexical answer about kol and bekhol from the contextual answer using a second independently located formula. Assess sufficiency of the two proposed arguments. -/

def amplificationScope (bare : Prop) (earlier : Prop) (separateFormula : Prop) := bare ∨ (earlier ∧ separateFormula)

theorem criterion (earlier : Prop) (separateFormula : Prop) : amplificationScope False earlier separateFormula ↔ earlier ∧ separateFormula := by
  unfold amplificationScope at *
  grind

theorem consequence (bare : Prop) (earlier : Prop) : amplificationScope bare earlier True ∧ ¬amplificationScope bare earlier False ↔ earlier ∧ ¬bare := by
  unfold amplificationScope at *
  grind

end Talmud.AmplificationScope
