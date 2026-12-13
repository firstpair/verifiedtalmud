import VerifiedTalmud.Catalog

namespace Talmud.YesterdayNews
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:8:5.
MODELING: Represent the two cases in Yose son of Abun’s closing explanation as sufficient permissions after immersion on receiving news of yesterday’s event. No blanket rule about actual burial is assumed. -/

def cases (p : Person) (death : Prop) (bones : Prop) (priorDay : Prop) (immersed : Prop) (eat : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (priorDay ∧ immersed ∧ (death ∨ bones) → eat)

theorem negativeInference (death : Prop) (bones : Prop) (priorDay : Prop) (immersed : Prop) (eat : Prop) : cases «rebbi-yose-b-rebbu-abun» death bones priorDay immersed eat → priorDay → immersed → ¬eat → ¬death ∧ ¬bones := by
  unfold cases at *
  grind

theorem noExtensionToToday (death : Prop) (bones : Prop) (priorDay : Prop) (immersed : Prop) (eat : Prop) : death ∨ bones → immersed → ¬eat → (cases «rebbi-yose-b-rebbu-abun» death bones priorDay immersed eat ↔ ¬priorDay) := by
  unfold cases at *
  grind

end Talmud.YesterdayNews
