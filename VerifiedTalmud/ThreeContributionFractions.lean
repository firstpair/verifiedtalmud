import VerifiedTalmud.Catalog

namespace Talmud.ThreeContributionFractions
open Catalog

/- SOURCE: Ketubot 100a:4–5.
MODELING: For a stock of six hundred times a positive unit, use exact fortieth, fiftieth and sixtieth shares to compare the authorized estimates for an agent unaware of a preferred rate. -/

def fractions (scale : Nat) (generous : Nat) (average : Nat) (small : Nat) := 0<scale ∧ 40*generous=600*scale ∧ 50*average=600*scale ∧ 60*small=600*scale

theorem equalDenominatorVariations (scale : Nat) (generous : Nat) (average : Nat) (small : Nat) : fractions scale generous average small → generous-average=average-small+scale := by
  unfold fractions at *
  grind

theorem notAnArithmeticMidpoint (scale : Nat) (generous : Nat) (average : Nat) (small : Nat) : fractions scale generous average small → small<average ∧ average<generous ∧ 2*average<small+generous := by
  unfold fractions at *
  grind

end Talmud.ThreeContributionFractions
