import VerifiedTalmud.Catalog

namespace Talmud.NightAndLightReports
open Catalog

/- SOURCE: Chullin 13b:11–13.
MODELING: For the time distinction only, Pappa supplies the lit case and Ashi contrasts its daylight analogy with the other text's comparison to blindness. Validity and advance permission are kept separate. -/

def reading (p : Person) (night : Prop) (torch : Prop) (prior : Prop) := p=«rav-pappa» ∧ (prior ↔ ¬night ∨ torch)

def retrospective (night : Prop) (valid : Prop) := night → valid

theorem splitVerdict (night : Prop) (torch : Prop) (prior : Prop) (valid : Prop) : reading «rav-pappa» night torch prior → retrospective night valid → (valid ∧ ¬prior ↔ night ∧ ¬torch) := by
  unfold reading retrospective at *
  grind

theorem hiddenDistinction (torch : Prop) : reading «rav-pappa» True torch True → ¬reading «rav-pappa» True torch False := by
  unfold reading at *
  grind

end Talmud.NightAndLightReports
