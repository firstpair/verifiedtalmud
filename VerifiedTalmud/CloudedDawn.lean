import VerifiedTalmud.Catalog

namespace Talmud.CloudedDawn
open Catalog

/- SOURCE: Yoma 28b:14.
MODELING: Rabbi distinguishes a spreading column from a narrow one. Add the school explanation that clouds can also spread moonlight, limiting the model to these two light sources. -/

def clearRule (p : Person) (solar : Prop) (spread : Prop) := p=rabi ∧ (spread ↔ solar)

def weather (solar : Prop) (cloud : Prop) (spread : Prop) := spread ↔ solar ∨ cloud

theorem mistakingMoonlight (solar : Prop) (cloud : Prop) (spread : Prop) : weather solar cloud spread → (¬clearRule rabi solar spread ↔ cloud ∧ ¬solar) := by
  unfold clearRule weather at *
  grind

theorem whatAbsenceTellsUs (solar : Prop) (cloud : Prop) (spread : Prop) : weather solar cloud spread → (¬spread ↔ ¬solar ∧ ¬cloud) := by
  unfold weather at *
  grind

end Talmud.CloudedDawn
