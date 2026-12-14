import VerifiedTalmud.Catalog

namespace Talmud.DistinctClause
open Catalog

/- SOURCE: Chullin 126a:1.
MODELING: Assume Yosei’s purity ruling adds a disagreement on one of two clauses. The other teacher must not already have ruled pure on that clause. -/

def distinct (a : Person) (first last targetsLast : Prop) := a=«rabbi-yose-b-chalafta» ∧ (targetsLast → ¬last) ∧ (¬targetsLast → ¬first)

theorem eliminatingRedundancy (firstPure : Prop) (lastPure : Prop) : lastPure → ∀ t : Prop, distinct «rabbi-yose-b-chalafta» firstPure lastPure t → ¬t ∧ ¬firstPure := by
  unfold distinct at *
  grind

theorem nonuniqueTarget (firstPure : Prop) (lastPure : Prop) : distinct «rabbi-yose-b-chalafta» firstPure lastPure True ∧ distinct «rabbi-yose-b-chalafta» firstPure lastPure False ↔ ¬firstPure ∧ ¬lastPure := by
  unfold distinct at *
  grind

end Talmud.DistinctClause
