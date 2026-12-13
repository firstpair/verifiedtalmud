import VerifiedTalmud.Catalog

namespace Talmud.AlleyRatio
open Catalog
set_option autoImplicit false

def alley (p : Person) (l w : Nat) := (p=«shmuel-(amora)» ∧ 2*w≤l) ∨ (p=«rav» ∧ w<l)

theorem gap (l w : Nat) : (alley «rav» l w ∧ ¬ alley «shmuel-(amora)» l w) ↔ w<l ∧ l<2*w := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold alley at *
  grind

theorem minimum (w : Nat) (h : 0<w) : (alley «rav» (w+1) w ↔ alley «shmuel-(amora)» (w+1) w) ↔ w=1 := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold alley at *
  grind

end Talmud.AlleyRatio
