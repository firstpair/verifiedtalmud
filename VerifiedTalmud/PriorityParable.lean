import VerifiedTalmud.Catalog

namespace Talmud.PriorityParable
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 3:9:3.
MODELING: Use Eleazar ben Abuna’s parable for the eighth day alone. Model making way by strict priority and the stated weight of Sabbath by a comparison with a benchmark for other commandments. -/

def ranking (p : Person) (sabbath : Nat) (rite : Nat) (other : Nat) := p=«rebbi-eleazar-b-rebbi-abuna» ∧ sabbath=other ∧ sabbath<rite

theorem transmittedWeight (sabbath : Nat) (rite : Nat) (other : Nat) : ranking «rebbi-eleazar-b-rebbi-abuna» sabbath rite other → other<rite ∧ rite-other=rite-sabbath := by
  unfold ranking at *
  grind

theorem noCommonUpperBound (sabbath : Nat) (rite : Nat) (other : Nat) : sabbath=other → rite≤other → rite≤sabbath ∧ ¬ranking «rebbi-eleazar-b-rebbi-abuna» sabbath rite other := by
  unfold ranking at *
  grind

end Talmud.PriorityParable
