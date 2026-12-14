import VerifiedTalmud.Catalog

namespace Talmud.CollectionVerse
open Catalog

/- SOURCE: Temurah 7a:6–8.
MODELING: Model the alternative version for Yose son of Yehuda. Assume a single use for the disputed clause and restrict alternatives to the two sources mentioned for collection. -/

def reading (p : Person) (privateAltar : Prop) (collection : Prop) (foreignSource : Prop) := p=«rabbi-yose-b-yehudah» ∧ (privateAltar → ¬collection) ∧ (collection ∨ foreignSource)

theorem necessityOfReplacement (privateAltar : Prop) (collection : Prop) (foreignSource : Prop) : reading «rabbi-yose-b-yehudah» privateAltar collection foreignSource → privateAltar → foreignSource := by
  unfold reading at *
  grind

theorem costOfWithholding (privateAltar : Prop) (collection : Prop) (foreignSource : Prop) : reading «rabbi-yose-b-yehudah» privateAltar collection foreignSource → ¬foreignSource → collection ∧ ¬privateAltar := by
  unfold reading at *
  grind

end Talmud.CollectionVerse
