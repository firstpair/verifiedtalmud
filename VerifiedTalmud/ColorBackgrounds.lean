import VerifiedTalmud.Catalog

namespace Talmud.ColorBackgrounds
open Catalog

/- SOURCE: Niddah 20a:10–11.
MODELING: Compare the unrestricted reading of Shmuel favored by Rav Ashi with the proposed exception for black. Ground denotes the background used. -/

def uniform (p : Person) (whiteGround : Prop) := p=«shmuel-(amora)» ∧ whiteGround

def exceptional (black : Prop) (whiteGround : Prop) (redGround : Prop) := (black → redGround) ∧ (¬black → whiteGround)

theorem locationOfDispute (black : Prop) (whiteGround : Prop) (redGround : Prop) : ¬(uniform «shmuel-(amora)» whiteGround ↔ exceptional black whiteGround redGround) ↔ black ∧ ¬(whiteGround ↔ redGround) := by
  unfold uniform exceptional at *
  grind

theorem exclusiveBackgrounds (black : Prop) (whiteGround : Prop) (redGround : Prop) : ¬(whiteGround ∧ redGround) → (uniform «shmuel-(amora)» whiteGround ∧ exceptional black whiteGround redGround ↔ ¬black ∧ whiteGround) := by
  unfold uniform exceptional at *
  grind

end Talmud.ColorBackgrounds
