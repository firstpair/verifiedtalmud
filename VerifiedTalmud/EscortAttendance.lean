import VerifiedTalmud.Catalog

namespace Talmud.EscortAttendance
open Catalog
set_option autoImplicit false

def interrupt (p : Person) (a n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a<n)

theorem last (a n : Nat) : (interrupt «rabbi-yehudah-b-ilai» a n ∧ ¬interrupt «rabbi-yehudah-b-ilai» (a+1) n ↔ n=a+1) := by
  unfold interrupt at *
  grind

theorem needed (a n k : Nat) (x : interrupt «rabbi-yehudah-b-ilai» a n) : (¬interrupt «rabbi-yehudah-b-ilai» (a+k) n ↔ n-a≤k) ∧ 0<n-a := by
  unfold interrupt at *
  grind

end Talmud.EscortAttendance
