import VerifiedTalmud.Catalog

namespace Talmud.FourFaces
open Catalog

/- SOURCE: Sanhedrin 103b:7.
MODELING: Yohanan distinguishes successive descriptions and numbers faces rather than objects. Hebrew cites II Chronicles 33:22 for the plural, English gives 33:19. -/

def stages (p : Person) (initial : Nat) (finalCount : Nat) := p=«rabbi-yochanan-b-napacha» ∧ initial=1 ∧ finalCount=4

theorem noCommonStage (initial : Nat) (finalCount : Nat) (common : Nat) : stages «rabbi-yochanan-b-napacha» initial finalCount → ¬(common=initial ∧ common=finalCount) := by
  unfold stages at *
  grind

theorem addedDirections (initial : Nat) (finalCount : Nat) : stages «rabbi-yochanan-b-napacha» initial finalCount → finalCount-initial=3 ∧ finalCount=4*initial := by
  unfold stages at *
  grind

end Talmud.FourFaces
