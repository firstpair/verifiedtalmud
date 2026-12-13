import VerifiedTalmud.Catalog

namespace Talmud.WitnessDays
open Catalog
set_option autoImplicit false

def warned (p : Person) (days incidents : Nat) :=
  if p = «rabbi-yehudah-b-ilai» then 3 ≤ days else 3 ≤ incidents

theorem comparison (d i : Nat) (h : d ≤ i) :
    (warned «rabbi-yehudah-b-ilai» d i → warned «rabbi-meir» d i) ∧
    (warned «rabbi-meir» d i ∧ ¬warned «rabbi-yehudah-b-ilai» d i ↔ 3 ≤ i ∧ d ≤ 2) := by
  simp [warned,show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide]
  omega

theorem common_minimum (d i : Nat) (h : d ≤ i)
    (a : warned «rabbi-yehudah-b-ilai» d i) (b : ¬warned «rabbi-meir» d (i-1)) :
    d = 3 ∧ i = 3 := by
  simp [warned,show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide] at a b
  omega

end Talmud.WitnessDays
