import VerifiedTalmud.Catalog

namespace Talmud.StablemanComparison
open Catalog
set_option autoImplicit false

def wealth (p : Person) (k s : Nat) := p=«king-shapur» ∧ (k<s)

theorem upper (k s b : Nat) (x : wealth «king-shapur» k s) (h : s≤b) : k<b ∧ b-k=(s-k)+(b-s) := by
  unfold wealth at *
  grind

theorem gap (k s d : Nat) (x : wealth «king-shapur» k s) : (wealth «king-shapur» (k+d) s ↔ d<s-k) ∧ ¬(wealth «king-shapur» s k) := by
  unfold wealth at *
  grind

end Talmud.StablemanComparison
