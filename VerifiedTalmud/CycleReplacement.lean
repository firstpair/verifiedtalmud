import VerifiedTalmud.Catalog

namespace Talmud.CycleReplacement
open Catalog
set_option autoImplicit false

def transition (n : Nat) (a b : Prop) := (1≤n ∧ n≤3 ∧ (a ↔ n<3) ∧ (b ↔ n=3))

theorem switchPoint (n : Nat) (a b : Prop) (h : transition n a b) : (a ↔ ¬b) ∧ (¬a ↔ n=3) := by
  unfold transition at *
  grind

theorem firstChange (n : Nat) (a b : Prop) (_x : transition n True False) (y : transition (n+1) a b) : b ↔ n=2 := by
  unfold transition at *
  grind

end Talmud.CycleReplacement
