import VerifiedTalmud.Catalog

namespace Talmud.LentilShells
open Catalog
set_option autoImplicit false

def reaches (p : Person) (food shells fig : Nat) :=
  fig ≤ food ∨ (p = «rabbi-yehudah-b-ilai» ∧ fig ≤ food + shells)

theorem decisive (a b u : Nat) :
    (reaches «rabbi-yehudah-b-ilai» a b u ∧ a < u) ↔ a < u ∧ u-a ≤ b := by
  unfold reaches at *
  grind

theorem invariant (a b c u : Nat) (h : c ≤ b) :
    reaches «rabbi-yehudah-b-ilai» (a+c) (b-c) u ↔ reaches «rabbi-yehudah-b-ilai» a b u := by
  unfold reaches at *
  grind

end Talmud.LentilShells
