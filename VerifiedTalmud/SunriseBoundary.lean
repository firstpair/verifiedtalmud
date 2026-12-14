import VerifiedTalmud.Catalog

namespace Talmud.SunriseBoundary
open Catalog

/- SOURCE: Sanhedrin 42a:7.
MODELING: Use ordered time coordinates to model Shimi bar Ashi’s disqualifying straddle of sunrise. A failed straddle does not establish validity. -/

def straddle (p : Person) (early : Nat) (late : Nat) (sunrise : Nat) := p=«rav-shimi-b-ashi» ∧ early<sunrise ∧ sunrise<late

theorem minimumGap (early : Nat) (late : Nat) (sunrise : Nat) : straddle «rav-shimi-b-ashi» early late sunrise → early+2≤late ∧ (late=early+2 → sunrise=early+1) := by
  unfold straddle at *
  grind

theorem uncertainSunrise (early : Nat) (late : Nat) (sunrise : Nat) : straddle «rav-shimi-b-ashi» early late sunrise → ∀ t u : Nat, straddle «rav-shimi-b-ashi» early late u → sunrise≤t → t≤u → straddle «rav-shimi-b-ashi» early late t := by
  unfold straddle at *
  grind

end Talmud.SunriseBoundary
