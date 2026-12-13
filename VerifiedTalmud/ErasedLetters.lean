import VerifiedTalmud.Catalog

namespace Talmud.ErasedLetters
open Catalog
set_option autoImplicit false

def letters (n : Nat) (s h : Prop) := ((s ↔ 1≤n) ∧ (h ↔ 2≤n))

theorem difference (n : Nat) : letters n True False ↔ n=1 := by
  unfold letters at *
  grind

theorem additional (n : Nat) (s h : Prop) (x : letters n s h) : letters (n+1) True s ∧ (h → s) := by
  unfold letters at *
  grind

end Talmud.ErasedLetters
