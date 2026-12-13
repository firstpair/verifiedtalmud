import VerifiedTalmud.Catalog

namespace Talmud.BettarRelativeYears
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:5:14.
MODELING: Use Rabbi Yose's interval of fifty-two elapsed years, without a proposed absolute date or inclusive dating convention. -/

def span (p : Person) (temple : Nat) (bettar : Nat) := p=«rabbi-yose-b-chalafta» ∧ bettar=temple+52

theorem uniqueMidpoint (temple : Nat) (bettar : Nat) (year : Nat) : span «rabbi-yose-b-chalafta» temple bettar → temple≤year → year≤bettar → (year-temple=bettar-year ↔ year=temple+26) := by
  unfold span at *
  grind

theorem remainingInterval (temple : Nat) (bettar : Nat) (year : Nat) : span «rabbi-yose-b-chalafta» temple bettar → year≤bettar → (bettar-year<10 ↔ temple+42<year) := by
  unfold span at *
  grind

end Talmud.BettarRelativeYears
