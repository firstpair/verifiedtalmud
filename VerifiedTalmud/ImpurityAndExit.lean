import VerifiedTalmud.Catalog

namespace Talmud.ImpurityAndExit
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:2:7.
MODELING: Follow Immi's Hebrew reply. The English reverses both outcomes. This is a correspondence between rulings and leaves the disputed impurity status open. -/

def hebrew (p : Person) (impure : Prop) (allowed : Prop) := p=«rabbi-ammi» ∧ (allowed ↔ ¬impure)

def english (impure : Prop) (allowed : Prop) := allowed ↔ impure

theorem irreconcilableDirections (impure : Prop) (allowed : Prop) : ¬(hebrew «rabbi-ammi» impure allowed ∧ english impure allowed) := by
  unfold hebrew english at *
  grind

theorem questionRemainsOpen  : hebrew «rabbi-ammi» True False ∧ hebrew «rabbi-ammi» False True := by
  unfold hebrew at *
  grind

end Talmud.ImpurityAndExit
