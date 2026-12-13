import VerifiedTalmud.Catalog

namespace Talmud.PruningCountsReading
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 8:1:11.
MODELING: Count independent episodes of both acts, holding other liabilities fixed. Distinguish the initial one-count interpretation of Zeira from the concluding correction. -/

def initial (p : Person) (paired : Nat) (other : Nat) (total : Nat) := p=«rav-zera» ∧ total=paired+other

def corrected (p : Person) (paired : Nat) (other : Nat) (total : Nat) := p=«rav-zera» ∧ total=2*paired+other

theorem equalityCriterion (paired : Nat) (other : Nat) (total : Nat) : initial «rav-zera» paired other total ∧ corrected «rav-zera» paired other total ↔ paired=0 ∧ total=other := by
  unfold initial corrected at *
  grind

theorem recoveringEpisodes (paired : Nat) (other : Nat) (total : Nat) : corrected «rav-zera» paired other total → total-(paired+other)=paired := by
  unfold corrected at *
  grind

end Talmud.PruningCountsReading
