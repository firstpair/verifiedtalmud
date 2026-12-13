import VerifiedTalmud.Catalog

namespace Talmud.CustodyDepletion
open Catalog

/- SOURCE: Bava Metzia 41a:16–17.
MODELING: Rav’s reported example is tested as evidence that unauthorized use need not entail a loss. The reply allows weakening, so liability is conditional data. -/

def custodyDepletion (p : Person) (liable : Prop) (weakened : Prop) (needsLoss : Prop) := p=rav ∧ ((liable ∧ needsLoss → weakened))

theorem criterion (liable : Prop) (weakened : Prop) (needsLoss : Prop) (h : custodyDepletion rav liable weakened needsLoss) (a : liable) (b : ¬weakened) : ¬needsLoss := by
  unfold custodyDepletion at *
  grind

theorem consequence (weakened : Prop) : custodyDepletion rav True weakened True ∧ custodyDepletion rav True weakened False ↔ weakened := by
  unfold custodyDepletion at *
  grind

end Talmud.CustodyDepletion
