import VerifiedTalmud.Catalog
/-! 70a:7–9. PARALLEL Judah counts months for a vow barring benefit and days for a vow barring produce. Keep the units separate. -/
namespace Talmud.TwoVowDurations
open Catalog

inductive UnitOfTime where | month | day deriving DecidableEq
def limit (p : Person) (priest : Bool) (produce : Bool) : UnitOfTime × Nat :=
  (if produce then .day else .month, if p = «rabbi-yehudah-b-ilai» ∧ priest then 2 else 1)

theorem extra (b : Bool) (n : Nat) :
    ((limit «rabbi-yehudah-b-ilai» false b).2 < n ∧ n ≤ (limit «rabbi-yehudah-b-ilai» true b).2) ↔ n = 2 := by
  simp [limit]; omega

theorem distinguish (p q b c : Bool) :
    limit «rabbi-yehudah-b-ilai» p b = limit «rabbi-yehudah-b-ilai» q c ↔ p = q ∧ b = c := by
  cases p <;> cases q <;> cases b <;> cases c <;> decide

end Talmud.TwoVowDurations
