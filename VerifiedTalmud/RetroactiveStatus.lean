import VerifiedTalmud.Catalog

namespace Talmud.RetroactiveStatus
open Catalog
set_option autoImplicit false

def adult (p : Person) (t d s : Nat) := (p=«rav» ∧ t≤d) ∨ (p=«shmuel-(amora)» ∧ s≤d)

theorem interval (t d s : Nat) : (adult «rav» t d s ∧ ¬adult «shmuel-(amora)» t d s) ↔ t≤d ∧ d<s := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold adult at *
  grind

theorem order (t d s : Nat) (x : t≤s) (h : adult «shmuel-(amora)» t d s) : adult «rav» t d s ∧ t≤d := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold adult at *
  grind

end Talmud.RetroactiveStatus
