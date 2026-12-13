import VerifiedTalmud.Catalog

namespace Talmud.InitialDefectException
open Catalog

/- SOURCE: Temurah 33b:9–10.
MODELING: Compare Shimon's altar distinction and original blemish exception with the opposition as quoted here. Restrict the second test to altar cases. Do not settle who the dissenters are. -/

def shimon (p : Person) (altar : Prop) (initial : Prop) (requiresStanding : Prop) := p=«shimon-bar-yochai» ∧ (requiresStanding ↔ altar ∧ ¬initial)

def opposition (altar : Prop) (requiresStanding : Prop) := altar → requiresStanding

theorem disputedAltarCases (altar : Prop) (initial : Prop) (requiresStanding : Prop) : altar → (¬(shimon «shimon-bar-yochai» altar initial requiresStanding ↔ opposition altar requiresStanding) ↔ initial) := by
  unfold shimon opposition at *
  grind

theorem scopeOfExemption (altar : Prop) (initial : Prop) (requiresStanding : Prop) : shimon «shimon-bar-yochai» altar initial requiresStanding → (¬requiresStanding ↔ ¬altar ∨ initial) := by
  unfold shimon at *
  grind

end Talmud.InitialDefectException
