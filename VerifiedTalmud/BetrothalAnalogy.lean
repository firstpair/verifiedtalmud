import VerifiedTalmud.Catalog

namespace Talmud.BetrothalAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 8:11:3.
MODELING: Zeira’s report of Hamnuna against assimilating death to divorce. For this argument take permission to remarry as necessary for the proposed entitlement. -/

def ground (p : Person) (free : Prop) (claim : Prop) := p=«rav-zera» ∧ (claim → free)

def analogy (ended : Prop) (claim : Prop) := ended → claim

theorem consequenceOfAnalogy (ended : Prop) (free : Prop) (claim : Prop) : ground «rav-zera» free claim → analogy ended claim → ended → free := by
  unfold ground analogy at *
  grind

theorem deathCase (ended : Prop) (free : Prop) (claim : Prop) : ground «rav-zera» free claim → ended → ¬free → ¬claim ∧ ¬analogy ended claim := by
  unfold ground analogy at *
  grind

end Talmud.BetrothalAnalogy
