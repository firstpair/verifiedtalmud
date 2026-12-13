import VerifiedTalmud.Catalog

namespace Talmud.HiddenFromSight
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:5:10.
MODELING: Contrast the initial exclusion based on the husband's eyes with the subsequent extension to both parties attributed to Yehuda. Track this condition only. -/

def literal (husbandSight : Prop) := husbandSight

def extended (p : Person) (husbandSight : Prop) (wifeSight : Prop) := p=«rabbi-yehudah-b-ilai» ∧ husbandSight ∧ wifeSight

theorem extraExclusion (husbandSight : Prop) (wifeSight : Prop) : literal husbandSight ∧ ¬extended «rabbi-yehudah-b-ilai» husbandSight wifeSight ↔ husbandSight ∧ ¬wifeSight := by
  unfold literal extended at *
  grind

theorem exchangeOfRoles (husbandSight : Prop) (wifeSight : Prop) : (extended «rabbi-yehudah-b-ilai» husbandSight wifeSight ↔ extended «rabbi-yehudah-b-ilai» wifeSight husbandSight) ∧ (extended «rabbi-yehudah-b-ilai» husbandSight wifeSight ↔ literal husbandSight ∧ literal wifeSight) := by
  unfold literal extended at *
  grind

end Talmud.HiddenFromSight
