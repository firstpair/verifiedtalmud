import VerifiedTalmud.Catalog

namespace Talmud.LocalReadingCalendar
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:1:11.
MODELING: In the reported fast day setting contrast the unqualified New Moon report with its local correction. Treat readings as exclusive alternatives. -/

def broad (moon : Prop) := moon

def localRule (eintab : Prop) (moon : Prop) := moon ↔ eintab

theorem testingTheReport (eintab : Prop) (moon : Prop) : broad moon ∧ localRule eintab moon ↔ moon ∧ eintab := by
  unfold broad localRule at *
  grind

theorem whichEvidenceMatters (eintab : Prop) (moon : Prop) : localRule eintab moon → (¬broad moon ↔ ¬eintab ∧ ¬moon) := by
  unfold broad localRule at *
  grind

end Talmud.LocalReadingCalendar
