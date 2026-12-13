import VerifiedTalmud.Catalog

namespace Talmud.ProviderMonths
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 7:1:1.
MODELING: Judah’s distinction is in whole months. The priestly case has one additional month. Model the exit threshold on the assumption that the obligation persists thereafter. Comparing with the anonymous thirty days requires separately specified elapsed days. -/

def exitDue (p : Person) (priest : Bool) (months : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ (if priest then 3 else 2) ≤ months

theorem separation (m : Nat) :
    (exitDue «rabbi-yehudah-b-ilai» false m ∧ ¬exitDue «rabbi-yehudah-b-ilai» true m) ↔ m=2 := by
  simp [exitDue]
  omega

theorem shift (m : Nat) :
    exitDue «rabbi-yehudah-b-ilai» true (m+1) ↔ exitDue «rabbi-yehudah-b-ilai» false m := by
  simp [exitDue]

theorem comparison (d m : Nat) :
    ((30 < d ↔ exitDue «rabbi-yehudah-b-ilai» false m) ∧
     (30 < d ↔ exitDue «rabbi-yehudah-b-ilai» true m)) ↔
      (d ≤ 30 ∧ m ≤ 1) ∨ (30 < d ∧ 3 ≤ m) := by
  simp [exitDue]
  omega

end Talmud.ProviderMonths
