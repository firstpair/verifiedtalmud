import VerifiedTalmud.Catalog

namespace Talmud.FamilySupport
open Catalog

/- SOURCE: Ketubot 49a:10–11.
MODELING: Meir’s proposed interpretation separates a mitzva from a binding support duty. The inference to sons concerns the former alone. -/

def familySupport (p : Person) (daughter : Prop) (son : Prop) (duty : Prop) := p=«rabbi-meir» ∧ (daughter ∧ (daughter → son) ∧ ¬duty)

theorem criterion (daughter : Prop) (son : Prop) (duty : Prop) (h : familySupport «rabbi-meir» daughter son duty) : son ∧ ¬duty := by
  unfold familySupport at *
  grind

theorem consequence (daughter : Prop) (son : Prop) (duty : Prop) (h : familySupport «rabbi-meir» daughter son duty) (k : son → duty) : False := by
  unfold familySupport at *
  grind

end Talmud.FamilySupport
