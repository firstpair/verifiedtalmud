import VerifiedTalmud.Catalog

namespace Talmud.FingerholdScope
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 3:1:6.
MODELING: Compare applicability of the fingerhold distinction under Meir and Yose. Do not infer external transfer to a loaf from a decision about hands. -/

def meir (p : Person) (contact : Prop) := p=«rabbi-meir» ∧ contact

def yose (p : Person) (contact : Prop) (pure : Prop) := p=«rabbi-yose-b-chalafta» ∧ contact ∧ pure

theorem differentCoverage (contact : Prop) (pure : Prop) : ¬(meir «rabbi-meir» contact ↔ yose «rabbi-yose-b-chalafta» contact pure) ↔ contact ∧ ¬pure := by
  unfold meir yose at *
  grind

theorem whenChangingPurityMatters (contact : Prop) : ¬(yose «rabbi-yose-b-chalafta» contact True ↔ yose «rabbi-yose-b-chalafta» contact False) ↔ meir «rabbi-meir» contact := by
  unfold meir yose at *
  grind

end Talmud.FingerholdScope
