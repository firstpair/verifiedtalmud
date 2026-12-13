import VerifiedTalmud.Catalog

namespace Talmud.BuriedGarlic
open Catalog
set_option autoImplicit false

/- Start from a gross inventory. Bundled garlic and the disputed
   underground items are recorded as disjoint subgroups. -/
def count (p : Person) (bundled buried total : Nat) :=
  total - bundled - (if p = «rabbi-yehudah-b-ilai» then buried else 0)

theorem interval (b h n t : Nat) (inventory : b+h ≤ n) :
    count «rabbi-yehudah-b-ilai» b h n < t ∧ t ≤ n - b ↔ n < t+b+h ∧ t+b ≤ n := by
  simp [count]
  omega

theorem same_total (b h n : Nat) (inventory : b+h ≤ n) :
    count «rabbi-yehudah-b-ilai» b h n = n-b ↔ h = 0 := by
  simp [count]
  omega

end Talmud.BuriedGarlic
