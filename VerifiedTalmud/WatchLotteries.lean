import VerifiedTalmud.Catalog

namespace Talmud.WatchLotteries
open Catalog
set_option autoImplicit false

def sessions (p : Person) (m w : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ (w≤m)

theorem capacity (m w : Nat) (x : sessions «rabbi-shmuel-b-yitzhak» m w) : (w=m ↔ m-w=0) ∧ (w<m ↔ 0<m-w) := by
  unfold sessions at *
  grind

theorem change (w : Nat) (x : sessions «rabbi-shmuel-b-yitzhak» 1 w) : (¬sessions «rabbi-shmuel-b-yitzhak» 1 (w+1) ↔ w=1) := by
  unfold sessions at *
  grind

end Talmud.WatchLotteries
