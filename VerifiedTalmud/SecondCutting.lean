import VerifiedTalmud.Catalog
/-! 9:3:1. SOURCE replanted terumah. MODELING only the number of cuttings required for eating, not transmission of impurity. -/
namespace Talmud.SecondCutting
open Catalog

def enough (v : Option Person) (cuts : Nat) := (if v = some «rabbi-yehudah-b-ilai» then 2 else 1) ≤ cuts

theorem separation (k : Nat) : enough none k ∧ ¬ enough (some «rabbi-yehudah-b-ilai») k ↔ k = 1 := by
  simp [enough]
  omega

theorem offset (k : Nat) : enough (some «rabbi-yehudah-b-ilai») (k+1) ↔ enough none k := by
  simp [enough]

theorem initial : ¬ enough (some «rabbi-yehudah-b-ilai») 0 ∧ ¬ enough none 0 := by simp [enough]

end Talmud.SecondCutting
