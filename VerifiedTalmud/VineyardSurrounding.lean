import VerifiedTalmud.Catalog

namespace Talmud.VineyardSurrounding
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 5:3:3.
MODELING: Use the closing reconstruction of the two positions despite the disrupted earlier wording. Treat Eliezer ben Jacob's generation as undetermined. -/

def elder (p : Person) (depthLikeHeight : Prop) (surrounds : Prop) := p=Person.eliezer ∧ depthLikeHeight ∧ surrounds

def other (depthLikeHeight : Prop) (surrounds : Prop) := depthLikeHeight ∧ ¬surrounds

theorem commonConcession (depthLikeHeight : Prop) (surrounds : Prop) : elder Person.eliezer depthLikeHeight surrounds ∨ other depthLikeHeight surrounds ↔ depthLikeHeight := by
  unfold elder other at *
  grind

theorem noConverseConcession (depthLikeHeight : Prop) (surrounds : Prop) : depthLikeHeight → (elder Person.eliezer depthLikeHeight surrounds ↔ ¬other depthLikeHeight surrounds) := by
  unfold elder other at *
  grind

end Talmud.VineyardSurrounding
