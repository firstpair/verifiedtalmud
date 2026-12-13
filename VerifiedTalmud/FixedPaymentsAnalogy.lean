import VerifiedTalmud.Catalog

namespace Talmud.FixedPaymentsAnalogy
open Catalog

/- SOURCE: Arakhin 14b:24–25.
MODELING: Abaye tests an argument against equal totals from distinct valuations by the separate fixed thirty case. These are the hypothetical totals being compared. -/

def test (p : Person) (royal : Nat) (ordinary : Nat) (driller : Nat) (tailor : Nat) := p=abaye ∧ royal=50 ∧ ordinary=50 ∧ driller=30 ∧ tailor=30

theorem uniformDifference (royal : Nat) (ordinary : Nat) (driller : Nat) (tailor : Nat) : test abaye royal ordinary driller tailor → royal-tailor=ordinary-driller ∧ royal-tailor=20 := by
  unfold test at *
  grind

theorem selectiveObjection (royal : Nat) (ordinary : Nat) (driller : Nat) (tailor : Nat) : test abaye royal ordinary driller tailor → ¬(royal=ordinary ∧ driller≠tailor) ∧ ¬(royal≠ordinary ∧ driller=tailor) := by
  unfold test at *
  grind

end Talmud.FixedPaymentsAnalogy
