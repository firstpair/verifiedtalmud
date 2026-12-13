import VerifiedTalmud.Catalog

namespace Talmud.DwellingDistress
open Catalog

/- SOURCE: Sanhedrin 106a:15.
MODELING: Yohanan’s examples include secure dwelling followed by adversity. Distinguish later trouble from immediate distress. -/

def reading (p : Person) (dwelling : Prop) (presentPeace : Prop) (laterTrouble : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (dwelling → ¬presentPeace ∨ laterTrouble)

theorem secureDwelling (dwelling : Prop) (presentPeace : Prop) (laterTrouble : Prop) : dwelling → presentPeace → (reading «rabbi-yochanan-b-napacha» dwelling presentPeace laterTrouble ↔ laterTrouble) := by
  unfold reading at *
  grind

theorem temporalDistinction  : reading «rabbi-yochanan-b-napacha» True True True ∧ ¬reading «rabbi-yochanan-b-napacha» True True False := by
  unfold reading at *
  grind

end Talmud.DwellingDistress
