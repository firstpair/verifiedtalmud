import VerifiedTalmud.Catalog

namespace Talmud.LuminousRanks
open Catalog
set_option autoImplicit false

def fits (speaker : Person) (admitted free : Nat) :=
  (speaker = «abaye» ∧ 36 ≤ admitted) ∨ (speaker = «shimon-bar-yochai» ∧ free = 2)

theorem different (a b : Nat) (x : fits «abaye» a b) (y : fits «shimon-bar-yochai» a b) : b+34 ≤ a := by
  have distinct : «abaye» ≠ «shimon-bar-yochai» := by decide
  unfold fits at *
  grind

theorem realize (n : Nat) :
    fits «abaye» (36+n) 2 ∧ fits «shimon-bar-yochai» (36+n) 2 ∧ ¬fits «shimon-bar-yochai» (36+n) (36+n) := by
  have distinct : «abaye» ≠ «shimon-bar-yochai» := by decide
  unfold fits at *
  grind

end Talmud.LuminousRanks
