import VerifiedTalmud.Catalog

namespace Talmud.LampsAfterUse
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:7:1.
MODELING: Compare a lamp not now lit. Burning denotes having burned this Sabbath and implies prior use. -/

def ordinary (used : Prop) := ¬used

def shimon (p : Person) (burning : Prop) := p=«shimon-bar-yochai» ∧ ¬burning

theorem intermediateLamp (used : Prop) (burning : Prop) : shimon «shimon-bar-yochai» burning ∧ ¬ordinary used ↔ used ∧ ¬burning := by
  unfold ordinary shimon at *
  grind

theorem noContraryCase (used : Prop) (burning : Prop) : (burning → used) → ordinary used → shimon «shimon-bar-yochai» burning := by
  unfold ordinary shimon at *
  grind

end Talmud.LampsAfterUse
