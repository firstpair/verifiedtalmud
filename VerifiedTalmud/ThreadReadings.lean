import VerifiedTalmud.Catalog

namespace Talmud.ThreadReadings
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:6:1–3.
MODELING: Compare the Mishnah’s inclusion of ear chips with the reading urged on Shmuel, keeping Yehuda's extension for neck threads. Evaluate permitted items individually. -/

def threadReadings (p : Person) (ordinary : Prop) (neck : Prop) (chips : Prop) (allowChips : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (ordinary ∨ neck ∨ (chips ∧ allowChips))

theorem criterion (ordinary : Prop) (neck : Prop) (chips : Prop) : threadReadings «rav-yehudah-b-yechezkel» ordinary neck chips True ∧ ¬threadReadings «rav-yehudah-b-yechezkel» ordinary neck chips False ↔ chips ∧ ¬ordinary ∧ ¬neck := by
  unfold threadReadings at *
  grind

theorem consequence (ordinary : Prop) (chips : Prop) : threadReadings «rav-yehudah-b-yechezkel» ordinary True chips False ∧ ¬threadReadings «rav-yehudah-b-yechezkel» ordinary False chips False ↔ ¬ordinary := by
  unfold threadReadings at *
  grind

end Talmud.ThreadReadings
