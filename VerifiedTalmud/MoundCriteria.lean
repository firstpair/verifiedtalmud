import VerifiedTalmud.Catalog
/-! 20b:2. DISPUTE The two definitions of near and old. Distance in cubits, age in years. Nearest means no mound is nearer. -/
namespace Talmud.MoundCriteria
open Catalog

def suspect (p : Person) (distance age : Nat) (nearest remembered : Bool) :=
  if p = «rabbi-meir» then distance ≤ 50 ∨ 60 ≤ age else
    p = «rabbi-yehudah-b-ilai» ∧ (nearest = true ∨ remembered = false)

theorem oneWay (d a : Nat) :
    (suspect «rabbi-meir» d a false true ∧ ¬ suspect «rabbi-yehudah-b-ilai» d a false true) ↔
    d ≤ 50 ∨ 60 ≤ a := by simp [suspect,show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide]

theorem otherWay (d a : Nat) :
    (suspect «rabbi-yehudah-b-ilai» d a true true ∧ ¬ suspect «rabbi-meir» d a true true) ↔
    50 < d ∧ a < 60 := by simp [suspect,show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide]

end Talmud.MoundCriteria
