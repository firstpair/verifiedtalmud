import VerifiedTalmud.Catalog

namespace Talmud.LotteryExtras
open Catalog
set_option autoImplicit false

def augment (b w n : Nat) := (b≤1 ∧ w≤1 ∧ n=13+b+2*w)

theorem recover (b w n : Nat) (h : augment b w n) : (n≥15 ↔ w=1) ∧ (n=16 ↔ w=1 ∧ b=1) := by
  unfold augment at *
  grind

theorem uniqueness (b w c d n : Nat) (x : augment b w n) (y : augment c d n) : b=c ∧ w=d := by
  unfold augment at *
  grind

end Talmud.LotteryExtras
