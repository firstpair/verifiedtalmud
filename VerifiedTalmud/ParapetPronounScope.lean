import VerifiedTalmud.Catalog

namespace Talmud.ParapetPronounScope
open Catalog

/- SOURCE: Chullin 136a:11–12.
MODELING: Compare an initial individual-ownership restriction with the reply excluding synagogues and study houses. Communal denotes those institutions, not joint private ownership. -/

def initial (shared : Prop) (hazard : Prop) := hazard ∧ ¬shared

def answer (communal : Prop) (hazard : Prop) := hazard ∧ ¬communal

theorem addedCases (shared : Prop) (communal : Prop) (hazard : Prop) : answer communal hazard ∧ ¬initial shared hazard ↔ hazard ∧ shared ∧ ¬communal := by
  unfold initial answer at *
  grind

theorem noOwnershipDistinction (shared : Prop) (communal : Prop) (hazard : Prop) : (initial shared hazard ↔ answer communal hazard) ↔ ¬hazard ∨ (shared ↔ communal) := by
  unfold initial answer at *
  grind

end Talmud.ParapetPronounScope
