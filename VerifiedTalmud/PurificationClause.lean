import VerifiedTalmud.Catalog

namespace Talmud.PurificationClause
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:13:4.
MODELING: Represent Meir’s restriction and Yose’s rejoinder about the additional clause. Added means the final phrase bears an independent extension. The issue is a future status, not a present ruling. -/

def restricted (p : Person) (purifies : Prop) := p=«rabbi-meir» ∧ ¬purifies

def extension (p : Person) (added : Prop) (purifies : Prop) := p=«rabbi-yose-b-chalafta» ∧ (purifies ↔ added)

theorem counterfactualAgreement (added : Prop) (purifies : Prop) : restricted «rabbi-meir» purifies → (extension «rabbi-yose-b-chalafta» added purifies ↔ ¬added) := by
  unfold restricted extension at *
  grind

theorem effectOfTheExtension (a : Prop) (b c d : Prop) : extension «rabbi-yose-b-chalafta» a b → extension «rabbi-yose-b-chalafta» c d → (¬(b ↔ d) ↔ ¬(a ↔ c)) := by
  unfold extension at *
  grind

end Talmud.PurificationClause
