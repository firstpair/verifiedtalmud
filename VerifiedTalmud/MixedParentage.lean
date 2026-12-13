import VerifiedTalmud.Catalog

namespace Talmud.MixedParentage
open Catalog

/- SOURCE: Chullin 79a:5–9.
MODELING: Use the competing readings of Yehuda's permission with a common maternal species. Same sires denotes matching paternal species. Certainty means paternity is disregarded. Restrict the model to the proposed test cases. -/

def reading (p : Person) (certain : Prop) (sameSires : Prop) (allowed : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (allowed ↔ certain ∨ sameSires)

theorem testOfCertainty (certain : Prop) (sameSires : Prop) (allowed : Prop) : reading «rabbi-yehudah-b-ilai» certain sameSires allowed → ¬sameSires → (allowed ↔ certain) := by
  unfold reading at *
  grind

theorem alternativeReconstruction (sameSires : Prop) : sameSires → reading «rabbi-yehudah-b-ilai» False sameSires True ∧ reading «rabbi-yehudah-b-ilai» True sameSires True := by
  unfold reading at *
  grind

end Talmud.MixedParentage
