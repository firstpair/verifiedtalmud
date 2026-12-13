import VerifiedTalmud.Catalog

namespace Talmud.ExcessiveBowing
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:5:16.
MODELING: Conflicting accounts of Yohanan’s response, distinct from the story involving Rabbi. The removal report is silent on rebuke. -/

def removal (p : Person) (removed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ removed

def correction (p : Person) (removed : Prop) (rebuked : Prop) := p=«rabbi-chiyya-b-abba» ∧ ¬removed ∧ rebuked

theorem exhaustion (removed : Prop) (rebuked : Prop) : removal «rabbi-yochanan-b-napacha» removed ∨ correction «rabbi-chiyya-b-abba» removed rebuked ↔ removed ∨ rebuked := by
  unfold removal correction at *
  grind

theorem rebukeAlone (rebuked : Prop) : rebuked → correction «rabbi-chiyya-b-abba» False rebuked ∧ removal «rabbi-yochanan-b-napacha» True ∧ ¬correction «rabbi-chiyya-b-abba» True rebuked := by
  unfold removal correction at *
  grind

end Talmud.ExcessiveBowing
