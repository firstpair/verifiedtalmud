import VerifiedTalmud.Catalog

namespace Talmud.OxCategoryOverlap
open Catalog

/- SOURCE: Bava Kamma 3b:15–19.
MODELING: Rav's redundancy objection assumes tooth damage is already included under ox. Compare the separate horn allocation in the reply for Shmuel. -/

def overlap (toothIncluded : Prop) (eating : Prop) (duplicate : Prop) := duplicate ↔ toothIncluded ∧ eating

def broad (p : Person) (toothIncluded : Prop) := p=rav ∧ toothIncluded

def separate (p : Person) (toothIncluded : Prop) (eating : Prop) := p=«shmuel-(amora)» ∧ ¬toothIncluded ∧ eating

theorem costOfBroadCoverage (toothIncluded : Prop) (eating : Prop) (duplicate : Prop) : overlap toothIncluded eating duplicate → broad rav toothIncluded → (duplicate ↔ eating) := by
  unfold overlap broad at *
  grind

theorem disambiguation (toothIncluded : Prop) (eating : Prop) (duplicate : Prop) : overlap toothIncluded eating duplicate → eating → (¬duplicate ↔ separate «shmuel-(amora)» toothIncluded eating ∧ ¬broad rav toothIncluded) := by
  unfold overlap broad separate at *
  grind

end Talmud.OxCategoryOverlap
