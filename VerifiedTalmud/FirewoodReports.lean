import VerifiedTalmud.Catalog

namespace Talmud.FirewoodReports
open Catalog
set_option autoImplicit false

def viewAt (p : Person) (broken : Bool) : Bool :=
  p = «shimon-bar-yochai» || (p = «rabbi-yehudah-b-ilai» && !broken)

theorem nested (b : Bool) :
    (viewAt «rabbi-nehemiyah» b = true → viewAt «rabbi-yehudah-b-ilai» b = true) ∧
    (viewAt «rabbi-yehudah-b-ilai» b = true → viewAt «shimon-bar-yochai» b = true) := by
  cases b <;> decide

theorem single_blind (b : Bool) :
    (viewAt «rabbi-yehudah-b-ilai» b = viewAt «shimon-bar-yochai» b ↔
     viewAt «rabbi-yehudah-b-ilai» (!b) = viewAt «rabbi-nehemiyah» (!b)) ∧
    (viewAt «rabbi-yehudah-b-ilai» b = viewAt «shimon-bar-yochai» b ∨
     viewAt «rabbi-yehudah-b-ilai» b = viewAt «rabbi-nehemiyah» b) := by
  cases b <;> decide

end Talmud.FirewoodReports
