import VerifiedTalmud.Catalog

namespace Talmud.BronchialScope
open Catalog

/- SOURCE: Chullin 49a:11.
MODELING: Compare an unrestricted bronchial reading with the reported gloss on Shimon. Only necessary conditions for the classification at issue. -/

def broad (large : Prop) (small : Prop) := large ∨ small

def restricted (p : Person) (large : Prop) := p=«rav-yirmeyah-b-abba» ∧ large

theorem onlySmallBranch (large : Prop) (small : Prop) : broad large small ∧ ¬restricted «rav-yirmeyah-b-abba» large ↔ small ∧ ¬large := by
  unfold broad restricted at *
  grind

theorem lossOfEvidence (large : Prop) (small : Prop) : broad large small → ¬small → restricted «rav-yirmeyah-b-abba» large := by
  unfold broad restricted at *
  grind

end Talmud.BronchialScope
