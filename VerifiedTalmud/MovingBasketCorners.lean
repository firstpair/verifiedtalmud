import VerifiedTalmud.Catalog

namespace Talmud.MovingBasketCorners
open Catalog

/- SOURCE: Niddah 4a:5–6.
MODELING: Compare Hezekiah's rejection of transfer from place to place with Rabbi Yohanan's acceptance. Prior means that the ordinary conditions for retroactive presumption apart from movement are met. -/

def restricted (elsewhere : Prop) (prior : Prop) (presumed : Prop) := presumed ↔ prior ∧ ¬elsewhere

def transferred (p : Person) (prior : Prop) (presumed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (presumed ↔ prior)

theorem discriminatingMovement (elsewhere : Prop) (prior : Prop) (presumed : Prop) : ¬(restricted elsewhere prior presumed ↔ transferred «rabbi-yochanan-b-napacha» prior presumed) ↔ prior ∧ elsewhere := by
  unfold restricted transferred at *
  grind

theorem recoveringTheRoute (elsewhere : Prop) (prior : Prop) (presumed : Prop) : restricted elsewhere prior presumed ∨ transferred «rabbi-yochanan-b-napacha» prior presumed → elsewhere → presumed → transferred «rabbi-yochanan-b-napacha» prior presumed ∧ prior ∧ ¬restricted elsewhere prior presumed := by
  unfold restricted transferred at *
  grind

end Talmud.MovingBasketCorners
