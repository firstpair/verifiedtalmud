import VerifiedTalmud.Catalog

namespace Talmud.HospitalityPairs
open Catalog

/- SOURCE: Bava Metzia 86b:15.
MODELING: Hama’s three pairings as sufficient reward relations, without assuming that every reward requires that act. -/

def pairs (p : Person) (milk : Prop) (standing : Prop) (water : Prop) (manna : Prop) (cloud : Prop) (well : Prop) := p=«rabbi-chami-b-chaninah» ∧ (milk → manna) ∧ (standing → cloud) ∧ (water → well)

theorem missingGift (milk : Prop) (standing : Prop) (water : Prop) (manna : Prop) (cloud : Prop) (well : Prop) : pairs «rabbi-chami-b-chaninah» milk standing water manna cloud well → milk ∧ standing ∧ water → ¬(manna ∧ cloud ∧ well) → False := by
  unfold pairs at *
  grind

theorem independence  : pairs «rabbi-chami-b-chaninah» True True False True True False ∧ ¬pairs «rabbi-chami-b-chaninah» True True True True True False := by
  unfold pairs at *
  grind

end Talmud.HospitalityPairs
