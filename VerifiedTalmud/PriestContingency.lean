import VerifiedTalmud.Catalog

namespace Talmud.PriestContingency
open Catalog
set_option autoImplicit false

def backup (p : Person) (n d : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (d≤n)

theorem nextLoss (n d : Nat) : (backup «rabbi-yehudah-b-ilai» (n+1) d ∧ ¬backup «rabbi-yehudah-b-ilai» n d) ↔ d=n+1 := by
  unfold backup at *
  grind

theorem regress (n : Nat) : backup «rabbi-yehudah-b-ilai» n n ∧ ¬backup «rabbi-yehudah-b-ilai» n (n+1) ∧ ¬(∀ d, backup «rabbi-yehudah-b-ilai» n d) := by
  unfold backup
  exact ⟨by grind, by grind, fun h => (Nat.not_succ_le_self n) (h (n+1)).2⟩

end Talmud.PriestContingency
