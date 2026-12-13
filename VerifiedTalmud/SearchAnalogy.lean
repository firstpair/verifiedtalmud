import VerifiedTalmud.Catalog

namespace Talmud.SearchAnalogy
open Catalog

/- SOURCE: Kiddushin 2b:13.
MODELING: Shimon uses a lost-object analogy to explain the active wording. Test the textual analogy alone, with an explicit bridge to grammatical agency. -/

def searchAnalogy (p : Person) (ownerSearch : Prop) (transfer : Prop) (active : Prop) := p=«shimon-bar-yochai» ∧ ((ownerSearch → transfer → active))

theorem criterion (transfer : Prop) : searchAnalogy «shimon-bar-yochai» True transfer False ↔ ¬transfer := by
  unfold searchAnalogy at *
  grind

theorem consequence : searchAnalogy «shimon-bar-yochai» True True True ∧ searchAnalogy «shimon-bar-yochai» True False True := by
  unfold searchAnalogy at *
  grind

end Talmud.SearchAnalogy
