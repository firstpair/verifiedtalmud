import VerifiedTalmud.Catalog

namespace Talmud.HalfOfValuation
open Catalog

/- SOURCE: Ketubot 46a:2.
MODELING: Distinguish half of the valuation from the valuation of a vital half. Model the protective decree aligning the former with the latter, measuring values in half units. The paragraph does not identify its proponent explicitly. -/

def aligned (whole : Nat) (half : Nat) (paid : Nat) := whole=2*half ∧ paid=whole

theorem differenceInAmounts (whole : Nat) (half : Nat) (paid : Nat) : aligned whole half paid → paid-half=half := by
  unfold aligned at *
  grind

theorem whenWordingHasNoCost (whole : Nat) (half : Nat) (paid : Nat) : aligned whole half paid → (paid=half ↔ whole=0) := by
  unfold aligned at *
  grind

end Talmud.HalfOfValuation
