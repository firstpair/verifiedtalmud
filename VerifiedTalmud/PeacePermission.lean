import VerifiedTalmud.Catalog

namespace Talmud.PeacePermission
open Catalog

/- SOURCE: Yevamot 65b:7–8.
MODELING: Compare permission in Elazar’s report with Natan’s mitzvah formulation. Assume a commanded act is permitted. Permission alone does not deny command. -/

def permission (p : Person) (allowed : Prop) := p=«rabbi-elazar-b-shimon» ∧ allowed

def mitzvah (p : Person) (commanded : Prop) := p=«rabbi-natan-habavli» ∧ commanded

theorem sharedMinimum (allowed : Prop) (commanded : Prop) : (commanded → allowed) → mitzvah «rabbi-natan-habavli» commanded → permission «rabbi-elazar-b-shimon» allowed := by
  unfold permission mitzvah at *
  grind

theorem converseCost  : permission «rabbi-elazar-b-shimon» True ∧ ¬mitzvah «rabbi-natan-habavli» False ∧ (False → True) := by
  unfold permission mitzvah at *
  grind

end Talmud.PeacePermission
