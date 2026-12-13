import VerifiedTalmud.Catalog

namespace Talmud.MaintenanceInference
open Catalog
set_option autoImplicit false

def support (p : Person) (s d : Nat) := (p=«rabbi-meir» ∨ p=«rabbi-yehudah-b-ilai») ∧ s=1 ∧ d=1 ∨ p=«rabbi-yohanan-b-berokah» ∧ s=0 ∧ d=0

theorem mismatch (q : Person) (s d : Nat) (x : support q s d) : s=d ∧ s<2 ∧ ¬(s=2 ∧ d=1) := by
  unfold support at *
  grind

theorem repair (s d : Nat) (x : support «rabbi-meir» s d ∨ support «rabbi-yehudah-b-ilai» s d) : support «rabbi-meir» s d ∧ support «rabbi-yehudah-b-ilai» s d ∧ ¬ support «rabbi-yohanan-b-berokah» s d ∧ s+1=2 ∧ d=1 := by
  have m : «rabbi-meir» ≠ «rabbi-yohanan-b-berokah» := by decide
  have j : «rabbi-yehudah-b-ilai» ≠ «rabbi-yohanan-b-berokah» := by decide
  unfold support at *
  grind

end Talmud.MaintenanceInference
