import VerifiedTalmud.Catalog

namespace Talmud.WatchFridays
open Catalog
set_option autoImplicit false

def visits (p : Person) (w h d : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ (h=7*w ∧ d=30*w)

theorem gap (w h d : Nat) (x : visits «rabbi-shmuel-b-yitzhak» w h d) (a : w>0) : 4*h < d ∧ d < 5*h := by
  unfold visits at *
  grind

theorem sync (w h d k y z : Nat) (x : visits «rabbi-shmuel-b-yitzhak» w h d) (t : visits «rabbi-shmuel-b-yitzhak» k y z) (hpos : 0<h) (j : h=z) : 210≤h ∧ h % 210=0 := by
  unfold visits at *
  grind

end Talmud.WatchFridays
