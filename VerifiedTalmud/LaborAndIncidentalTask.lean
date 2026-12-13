import VerifiedTalmud.Catalog

namespace Talmud.LaborAndIncidentalTask
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:1:1–2.
MODELING: Compare the penalty explanation reported by Rabbi Abbahu from Rabbi Yohanan with a test based on any actual handling. Hold the incidental task to the stated other-work contract and suppose the principal assignment was performed. -/

def penalty (p : Person) (hiredForWine : Prop) (barred : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (barred ↔ hiredForWine)

def work (hiredForWine : Prop) (incident : Prop) (handled : Prop) := (handled ↔ hiredForWine ∨ incident) ∧ (incident → ¬hiredForWine)

theorem incidentalWork (hiredForWine : Prop) (incident : Prop) (handled : Prop) (barred : Prop) : work hiredForWine incident handled → penalty «rabbi-yochanan-b-napacha» hiredForWine barred → (¬(barred ↔ handled) ↔ incident) := by
  unfold penalty work at *
  grind

theorem evidentiaryDirection (hiredForWine : Prop) (incident : Prop) (handled : Prop) (barred : Prop) : work hiredForWine incident handled → penalty «rabbi-yochanan-b-napacha» hiredForWine barred → (barred → handled) ∧ (handled ∧ ¬barred → ¬hiredForWine ∧ incident) := by
  unfold penalty work at *
  grind

end Talmud.LaborAndIncidentalTask
