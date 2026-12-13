import VerifiedTalmud.Catalog
/-! 73a:3–6. TRANSMISSION Compare only the tests with one hundred and three hundred container openings. -/
namespace Talmud.LayersOfFigs
open Catalog

def lifts (via source : Person) (n : Nat) :=
  (via = «rabbi-meir» ∧ source = «rabbi-yehoshua-b-hananyah» ∧ 100 ≤ n) ∨ (via = «rabbi-yehudah-b-ilai» ∧ source = «rabbi-eliezer-b-hyrcanus» ∧ 100 ≤ n)

theorem shift (n : Nat) : lifts «rabbi-meir» «rabbi-yehoshua-b-hananyah» n ↔ lifts «rabbi-yehudah-b-ilai» «rabbi-eliezer-b-hyrcanus» n := by
  simp [lifts]; grind

theorem divergence : lifts «rabbi-meir» «rabbi-yehoshua-b-hananyah» 300 ∧ ¬ lifts «rabbi-yehudah-b-ilai» «rabbi-yehoshua-b-hananyah» 300 := by
  unfold lifts; decide

end Talmud.LayersOfFigs
