import VerifiedTalmud.Catalog

namespace Talmud.CompetingReports
open Catalog

/- SOURCE: Yevamot 95a:3.
MODELING: The two reports concern the same two schools. The mother flag selects the mother-in-law case over the sister case. The Shammai flag selects his school only. -/

def disqualified (p : Person) (mother : Prop) (stricter : Prop) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (mother ∨ stricter)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (mother ∧ stricter))

theorem contrast (mother : Prop) (stricter : Prop) : disqualified «rabbi-yehudah-b-ilai» mother stricter ∧ ¬disqualified «rabbi-yose-b-chalafta» mother stricter ↔ (mother ↔ ¬stricter) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold disqualified; grind

theorem intersection (mother : Prop) (stricter : Prop) : disqualified «rabbi-yehudah-b-ilai» mother stricter ∧ disqualified «rabbi-yose-b-chalafta» mother stricter ↔ mother ∧ stricter := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold disqualified; grind

end Talmud.CompetingReports
