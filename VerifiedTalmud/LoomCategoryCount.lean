import VerifiedTalmud.Catalog

namespace Talmud.LoomCategoryCount
open Catalog

/- SOURCE: Shabbat 75b:6.
MODELING: Compare the categories represented in a set of labors under Rabbi Yehuda's additions and the reply. Count the two disputed operations once apiece when present. Overlap counts those for which the corresponding parent activity is also present. Their two parent categories are distinct. Do not infer separate liability for all derivatives. -/

def expanded (p : Person) (added : Nat) (overlap : Nat) := p=«rabbi-yehudah-b-ilai» ∧ added≤2 ∧ overlap≤added

theorem groupDifference (basic : Nat) (added : Nat) (overlap : Nat) : expanded «rabbi-yehudah-b-ilai» added overlap → basic+(added-overlap)+overlap=basic+added := by
  unfold expanded at *
  grind

theorem largestSeparation (basic : Nat) (added : Nat) (overlap : Nat) : expanded «rabbi-yehudah-b-ilai» added overlap → (basic+(added-overlap)+2=basic+added ↔ added=2 ∧ overlap=2) := by
  unfold expanded at *
  grind

end Talmud.LoomCategoryCount
