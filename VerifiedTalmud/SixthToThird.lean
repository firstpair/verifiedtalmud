import VerifiedTalmud.Catalog

namespace Talmud.SixthToThird
open Catalog

/- SOURCE: Bava Metzia 50b:1–2.
MODELING: Use a common positive denominator for the comparison. Take the portion from one sixth up to but excluding one third to avoid deciding the upper boundary. -/

def interval (p : Person) (price : Nat) (gap : Nat) := p=«rabbi-tarfon» ∧ price≤6*gap ∧ 3*gap<price

def exactSixth (price : Nat) (gap : Nat) := price=6*gap

theorem extension (price : Nat) (gap : Nat) : interval «rabbi-tarfon» price gap ∧ ¬exactSixth price gap ↔ 3*gap<price ∧ price<6*gap := by
  unfold interval exactSixth at *
  grind

theorem doublingTheDisparity (price : Nat) (gap : Nat) : interval «rabbi-tarfon» price gap → ¬interval «rabbi-tarfon» price (gap+gap) := by
  unfold interval at *
  grind

end Talmud.SixthToThird
