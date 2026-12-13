import VerifiedTalmud.Catalog
/-! 19a:5. A simplified two-component model of Yose’s objection. No physical densities are asserted. -/
namespace Talmud.ForearmProxy
open Catalog

def estimate (p : Person) (flesh bone : Nat) :=
  if p = «rabbi-yehudah-b-ilai» then flesh + bone else 0
def weight (flesh bone : Nat) := flesh + 2 * bone
theorem ambiguity (a b : Nat) : estimate «rabbi-yehudah-b-ilai» (a+1) b = estimate «rabbi-yehudah-b-ilai» a (b+1) ∧
    weight (a+1) b ≠ weight a (b+1) := by simp [estimate,weight]; omega
theorem missing (a b c d : Nat) (h : estimate «rabbi-yehudah-b-ilai» a b = estimate «rabbi-yehudah-b-ilai» c d) :
    weight a b = weight c d ↔ b = d := by simp [estimate,weight] at *; omega

end Talmud.ForearmProxy
