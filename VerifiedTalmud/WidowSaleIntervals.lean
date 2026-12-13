import VerifiedTalmud.Catalog
/-! 97a:2–4. RULING Record the interval between sales in months and the interval between payments in days. -/
namespace Talmud.WidowSaleIntervals
open Catalog

def schedule (p : Person) : Nat × Nat :=
  if p = «rav-huna» then (12,30) else if p = «rav-yehudah-b-yechezkel» ∨ p = «amemar» then (6,30) else (0,0)

theorem adoption : schedule «amemar» = schedule «rav-yehudah-b-yechezkel» ∧ schedule «amemar» ≠ schedule «rav-huna» ∧
    (schedule «amemar»).2 = (schedule «rav-huna»).2 := by decide

theorem frequency (n m : Nat) :
    (schedule «rav-huna»).1 * n = (schedule «rav-yehudah-b-yechezkel»).1 * m ↔ m = 2*n := by
  change 12*n = 6*m ↔ _; omega

end Talmud.WidowSaleIntervals
