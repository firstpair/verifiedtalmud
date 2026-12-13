import VerifiedTalmud.Catalog

namespace Talmud.PurchasedTithe
open Catalog

/- SOURCE: Bekhorot 11b:9.
MODELING: Joshua ben Levi distinguishes purchased lots of smoothed untithed grain by seller. Measure the quantity under the stated requirement before taking a fraction. No other tithe exemption is implied. -/

def entire (p : Person) (domestic : Nat) (other : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (domestic+other=domestic)

theorem criterion (domestic : Nat) (other : Nat) : ¬entire «rabbi-yehoshua-b-levi» domestic other ↔ 0<other := by
  unfold entire at *
  grind

theorem consequence (domestic : Nat) (other : Nat) (x y : Nat) : entire «rabbi-yehoshua-b-levi» (domestic+x) (other+y) ↔ entire «rabbi-yehoshua-b-levi» domestic other ∧ entire «rabbi-yehoshua-b-levi» x y := by
  unfold entire at *
  grind

end Talmud.PurchasedTithe
