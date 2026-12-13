import VerifiedTalmud.Catalog

namespace Talmud.CompulsionYears
open Catalog
set_option autoImplicit false

def additional (p : Person) (y : Nat) (u c : Prop) := p=«shmuel-(amora)» ∧ ((u ∨ 10≤y) → c)

theorem extra (y : Nat) (u : Prop) : (additional «shmuel-(amora)» y u False ↔ ¬u) ↔ (10≤y → u) := by
  unfold additional at *
  grind

theorem threshold (y d : Nat) (h : y<10) : ¬additional «shmuel-(amora)» (y+d) False False ↔ 10-y≤d := by
  unfold additional at *
  grind

end Talmud.CompulsionYears
