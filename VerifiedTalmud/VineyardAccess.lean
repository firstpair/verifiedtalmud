import VerifiedTalmud.Catalog

namespace Talmud.VineyardAccess
open Catalog
set_option autoImplicit false

def visits (p : Person) (n k r : Nat) := p=«issi-b-yehudah» ∧ (k≤n ∧ r=n-k)

theorem exhaustion (n : Nat) (h : 0<n) : visits «issi-b-yehudah» n (n-1) 1 ∧ visits «issi-b-yehudah» n n 0 ∧ (∀ k r, visits «issi-b-yehudah» n k r → k<n → 0<r) := by
  unfold visits at *
  grind

theorem reserve (n k r m : Nat) (x : visits «issi-b-yehudah» n k r) : m≤r ↔ k+m≤n := by
  unfold visits at *
  grind

end Talmud.VineyardAccess
