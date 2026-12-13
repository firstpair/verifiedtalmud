import VerifiedTalmud.Catalog

namespace Talmud.TerraceTerms
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 3:6:1–2.
MODELING: Test Crispus’s reported restrictive setting for the two terms against the terrace contrast. Restrict to after the rains in the two specified years. Do not resolve the competing interpretation of ploughing. -/

def allowed (r p : Person) (seventh preparesNext : Prop) :=
 r=«rebbi-crispus» ∧ p=«rabbi-yochanan-b-napacha» ∧ seventh ∧ preparesNext

theorem gap (s a : Prop) : s ∧ ¬allowed «rebbi-crispus» «rabbi-yochanan-b-napacha» s a ↔ s ∧ ¬a := by
  unfold allowed at *
  grind

theorem compareYears (p : Prop) : allowed «rebbi-crispus» «rabbi-yochanan-b-napacha» True p ∧ ¬allowed «rebbi-crispus» «rabbi-yochanan-b-napacha» False p ↔ p := by
  unfold allowed at *
  grind

end Talmud.TerraceTerms
