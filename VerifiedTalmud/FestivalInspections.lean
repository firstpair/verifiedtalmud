import VerifiedTalmud.Catalog

namespace Talmud.FestivalInspections
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:5:1.
MODELING: Count independent inspections classified by anticipated direction. Compare Meir’s permitted maximum with the sages’ moratorium. -/

def meir (p : Person) (lighter : Nat) (seen : Nat) := p=«rabbi-meir» ∧ seen=lighter

def moratorium (seen : Nat) := seen=0

theorem equalLimits (lighter : Nat) (seen : Nat) : meir «rabbi-meir» lighter seen ∧ moratorium seen ↔ seen=0 ∧ lighter=0 := by
  unfold meir moratorium at *
  grind

theorem deferredMajority (lighter : Nat) (stricter : Nat) (seen : Nat) : meir «rabbi-meir» lighter seen → (2*(lighter+stricter-seen)>lighter+stricter ↔ stricter>lighter) := by
  unfold meir at *
  grind

end Talmud.FestivalInspections
