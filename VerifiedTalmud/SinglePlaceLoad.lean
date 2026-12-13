import VerifiedTalmud.Catalog

namespace Talmud.SinglePlaceLoad
open Catalog

/- SOURCE: Jerusalem Talmud Demai 2:1:20.
MODELING: Reconstruct Abba bar Kahana's corrected raisin claim for two localities and additive supply. The example distinguishes a bound on every single source from one on pooled output. -/

def localLimit (p : Person) (first : Nat) (second : Nat) (loadSize : Nat) := p=«rebbi-abba-b-kahana» ∧ first<loadSize ∧ second<loadSize

def pooled (first : Nat) (second : Nat) (loadSize : Nat) := first+second≥loadSize

theorem necessaryContributors (first : Nat) (second : Nat) (loadSize : Nat) : localLimit «rebbi-abba-b-kahana» first second loadSize → pooled first second loadSize → first>0 ∧ second>0 ∧ loadSize≥2 := by
  unfold localLimit pooled at *
  grind

theorem constructiveCounterexample (loadSize : Nat) : loadSize>1 → localLimit «rebbi-abba-b-kahana» 1 (loadSize-1) loadSize ∧ pooled 1 (loadSize-1) loadSize := by
  unfold localLimit pooled at *
  grind

end Talmud.SinglePlaceLoad
