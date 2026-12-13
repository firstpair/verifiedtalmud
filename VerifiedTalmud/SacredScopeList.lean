import VerifiedTalmud.Catalog

namespace Talmud.SacredScopeList
open Catalog

/- SOURCE: Chullin 17b:13–15.
MODELING: Compare Reish Lakish's three sacred measures and Rav Hisda's additional ordinary case solely as a question of the enumeration's scope. -/

def counting (p : Person) (sacred : Nat) (common : Nat) (total : Nat) := p=«rabbi-shimon-b-lakish» ∧ sacred=3 ∧ total=sacred+common

theorem differentUniverse (sacred : Nat) (common : Nat) (total : Nat) : counting «rabbi-shimon-b-lakish» sacred common total → (total=4 ↔ common=1) := by
  unfold counting at *
  grind

theorem noContradiction (sacred : Nat) (common : Nat) (total : Nat) : counting «rabbi-shimon-b-lakish» sacred common total → (total=sacred ↔ common=0) := by
  unfold counting at *
  grind

end Talmud.SacredScopeList
