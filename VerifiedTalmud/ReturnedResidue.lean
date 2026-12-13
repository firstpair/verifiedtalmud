import VerifiedTalmud.Catalog

namespace Talmud.ReturnedResidue
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:9.
MODELING: Justus’s objection relies on comparability with recoverable residue. Use the reply that fire removes edibility as a relevant difference. -/

def analogy (p : Person) (tilted : Prop) (edible : Prop) := p=«rebbi-justus-b-shunem» ∧ tilted ∧ edible

def reply (edible : Prop) (fire : Prop) := fire → ¬edible

theorem excludedComparison (tilted : Prop) (edible : Prop) (fire : Prop) : reply edible fire → fire → ¬analogy «rebbi-justus-b-shunem» tilted edible := by
  unfold analogy reply at *
  grind

theorem missingPremise (tilted : Prop) (edible : Prop) (fire : Prop) : reply edible fire → analogy «rebbi-justus-b-shunem» tilted edible → ¬fire := by
  unfold analogy reply at *
  grind

end Talmud.ReturnedResidue
