import VerifiedTalmud.Catalog

namespace Talmud.FridayCourtContexts
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 1:1:8.
MODELING: For the Friday question distinguish the practical restriction reported in Abbahu's name from the quoted distinction of case types. Adopt the order of the closing reconciliation: practical ban first, Torah-level discussion second. Limit to the two kinds of proceeding mentioned. -/

def restriction (p : Person) (practice : Prop) (monetary : Prop) (allowed : Prop) := p=«rabbi-abahu» ∧ ((practice ∧ monetary) → ¬allowed)

def quoted (monetary : Prop) (allowed : Prop) := allowed ↔ monetary

theorem impossiblePracticalReading (monetary : Prop) : ¬(restriction «rabbi-abahu» True monetary True ∧ quoted monetary True ∨ restriction «rabbi-abahu» True monetary False ∧ quoted monetary False) ↔ monetary := by
  unfold restriction quoted at *
  grind

theorem implicationOfDistinctContexts (practical : Prop) (theoretical monetary : Prop) : restriction «rabbi-abahu» True monetary practical → quoted monetary theoretical → monetary → ¬practical ∧ theoretical := by
  unfold restriction quoted at *
  grind

end Talmud.FridayCourtContexts
