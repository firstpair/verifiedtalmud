import VerifiedTalmud.Catalog

namespace Talmud.IntentFine
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 5:5:4.
MODELING: For the listed acts distinguish payment liability from its characterization as a fine in Johanan’s report. -/

def liability (deliberate : Prop) (paid : Prop) := paid ↔ deliberate

def kind (p : Person) (paid : Prop) (penalty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (paid → penalty)

theorem characterization (deliberate : Prop) (paid : Prop) (penalty : Prop) : liability deliberate paid → kind «rabbi-yochanan-b-napacha» paid penalty → deliberate → penalty := by
  unfold liability kind at *
  grind

theorem excludingFines (deliberate : Prop) (paid : Prop) (penalty : Prop) : ¬penalty → (liability deliberate paid ∧ kind «rabbi-yochanan-b-napacha» paid penalty ↔ ¬deliberate ∧ ¬paid) := by
  unfold liability kind at *
  grind

end Talmud.IntentFine
