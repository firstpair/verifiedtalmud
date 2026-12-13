import VerifiedTalmud.Catalog

namespace Talmud.TwilightRunner
open Catalog

/- SOURCE: Bava Kamma 32a:17–19.
MODELING: Yohanan reconciles the runner’s exception with the anonymous Mishnah. Consider a lone runner against a walker. -/

def twilightRunner (p : Person) (friday : Prop) (twilight : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (friday ∧ twilight)

theorem criterion (friday : Prop) : twilightRunner «rabbi-yochanan-b-napacha» friday True ∧ ¬twilightRunner «rabbi-yochanan-b-napacha» friday False ↔ friday := by
  unfold twilightRunner at *
  grind

theorem consequence (friday : Prop) (twilight : Prop) : ¬twilightRunner «rabbi-yochanan-b-napacha» friday twilight ↔ ¬friday ∨ ¬twilight := by
  unfold twilightRunner at *
  grind

end Talmud.TwilightRunner
