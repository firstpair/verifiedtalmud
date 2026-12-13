import VerifiedTalmud.Catalog
/-! 22a:1–2. DISPUTE Compare both assets and the two individual schedules with the Sages’ constant sixty-day schedule. -/
namespace Talmud.ProclamationDays
open Catalog

def schedule (p : Person) (sacred : Bool) : Nat :=
  (if p = «rabbi-meir» then 30 else 60) + (if sacred then 30 else 0)

theorem translate (s : Bool) : schedule «rabbi-yehudah-b-ilai» s = schedule «rabbi-meir» s + 30 := by
  cases s <;> decide

theorem middle (x y : Bool) :
    schedule «rabbi-meir» x = schedule «rabbi-yehudah-b-ilai» y ↔ x = true ∧ y = false := by
  cases x <;> cases y <;> decide

theorem constantComparison (s : Bool) :
    schedule «rabbi-meir» s ≤ 60 ∧ 60 ≤ schedule «rabbi-yehudah-b-ilai» s ∧
    (schedule «rabbi-meir» s = 60 ↔ schedule «rabbi-yehudah-b-ilai» s ≠ 60) := by cases s <;> decide

end Talmud.ProclamationDays
