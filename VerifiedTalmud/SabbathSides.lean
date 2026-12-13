import VerifiedTalmud.Catalog

namespace Talmud.SabbathSides
open Catalog
set_option autoImplicit false

def afterDay (d : Nat) := (1≤d ∧ d≤3)

theorem reflection (d : Nat) (x : 1≤d) (y : d≤6) : afterDay d ↔ ¬afterDay (7-d) := by
  unfold afterDay at *
  grind

theorem nearer (d : Nat) (x : 1≤d) (y : d≤6) : afterDay d ↔ d<7-d := by
  unfold afterDay at *
  grind

end Talmud.SabbathSides
