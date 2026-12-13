import VerifiedTalmud.Catalog

namespace Talmud.SeasonalBlessingQuestion
open Catalog

/- SOURCE: Eruvin 40b:7–8.
MODELING: Compare the two proposed duty tests in Rabba's question with the festival restriction ascribed jointly to Rav and Shmuel. Optional recitation is considered separately. -/

def seasonal (recurring : Prop) := recurring

def limited (p : Person) (pilgrimage : Prop) := (p=rav ∨ p=«shmuel-(amora)») ∧ pilgrimage

theorem onlySeasonalOccasions (recurring : Prop) (pilgrimage : Prop) : (pilgrimage → recurring) → (¬(seasonal recurring ↔ limited rav pilgrimage) ↔ recurring ∧ ¬pilgrimage) := by
  unfold seasonal limited at *
  grind

theorem permissionCannotDecide (recurring : Prop) (pilgrimage : Prop) (optional : Prop) : optional → recurring → ¬pilgrimage → (seasonal recurring ∨ optional) ∧ (limited «shmuel-(amora)» pilgrimage ∨ optional) ∧ ¬(seasonal recurring ↔ limited «shmuel-(amora)» pilgrimage) := by
  unfold seasonal limited at *
  grind

end Talmud.SeasonalBlessingQuestion
