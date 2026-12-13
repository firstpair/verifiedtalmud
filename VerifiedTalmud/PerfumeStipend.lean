import VerifiedTalmud.Catalog

namespace Talmud.PerfumeStipend
open Catalog

/- SOURCE: Ketubot 66b:10.
MODELING: Use the single day in Rav Yehuda’s report of Rav. Split the designated sum between two nonnegative expense categories. No daily recurrence assumed. -/

def budget (r p : Person) (a b : Nat) := r=«rav-yehudah-b-yechezkel» ∧ p=rav ∧ a+b=400

theorem half (a b : Nat) (h : budget «rav-yehudah-b-yechezkel» rav a b) : a≥200 ∨ b≥200 := by
  unfold budget at *
  grind

theorem shift (a b c d : Nat) (h : budget «rav-yehudah-b-yechezkel» rav a b) (k : budget «rav-yehudah-b-yechezkel» rav c d) : a-c=d-b := by
  unfold budget at *
  grind

end Talmud.PerfumeStipend
