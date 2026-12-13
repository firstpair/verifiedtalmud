import VerifiedTalmud.Catalog

namespace Talmud.DistinctFeatures
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 4:9:4.
MODELING: Use Meir’s grouping of the three distinctions by their stated purposes. Property refers to the paired face and understanding distinctions, personal to voice. Formalize coverage of the list alone. -/

def mapping (p : Person) (face : Prop) (mind : Prop) (voice : Prop) (property : Prop) (personal : Prop) := p=«rabbi-meir» ∧ (property ↔ face ∧ mind) ∧ (personal ↔ voice)

theorem exhaustingTheList (face : Prop) (mind : Prop) (voice : Prop) (property : Prop) (personal : Prop) : mapping «rabbi-meir» face mind voice property personal → (property ∧ personal ↔ face ∧ mind ∧ voice) := by
  unfold mapping at *
  grind

theorem independentDirections  : mapping «rabbi-meir» True True False True False ∧ mapping «rabbi-meir» True False True False True := by
  unfold mapping at *
  grind

end Talmud.DistinctFeatures
