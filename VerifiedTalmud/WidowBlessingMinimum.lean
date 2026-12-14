import VerifiedTalmud.Catalog

namespace Talmud.WidowBlessingMinimum
open Catalog
set_option autoImplicit false

def duration (v b : Prop) (n : Nat) := ((v ∨ b) ∧ n=7 ∨ ¬v ∧ ¬b ∧ n=1)

theorem diagnose (v b : Prop) (n : Nat) (h : duration v b n) : (n<7 ↔ ¬v ∧ ¬b) ∧ 1≤n := by
  unfold duration at *
  grind

theorem widow (n m : Nat) (x : duration False True n) (y : duration False False m) : n-m=6 ∧ m=1 := by
  unfold duration at *
  grind

end Talmud.WidowBlessingMinimum
