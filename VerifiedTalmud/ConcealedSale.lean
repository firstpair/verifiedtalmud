import VerifiedTalmud.Catalog

namespace Talmud.ConcealedSale
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 10:9:1.
MODELING: Compare the locally permitted purchases of linen or calves with the concealment prohibition. Do not apply the latter by inference to the separately listed eggs and chickens. -/

def concealedSale (linenGalilee : Prop) (calvesSharon : Prop) (hidden : Prop) := (linenGalilee ∨ calvesSharon) ∧ ¬hidden

theorem criterion (linenGalilee : Prop) (calvesSharon : Prop) : concealedSale linenGalilee calvesSharon False ∧ ¬concealedSale linenGalilee calvesSharon True ↔ linenGalilee ∨ calvesSharon := by
  unfold concealedSale at *
  grind

theorem consequence (linenGalilee : Prop) (calvesSharon : Prop) (hidden : Prop) : concealedSale linenGalilee calvesSharon hidden ∧ ¬concealedSale False calvesSharon hidden ↔ linenGalilee ∧ ¬calvesSharon ∧ ¬hidden := by
  unfold concealedSale at *
  grind

end Talmud.ConcealedSale
