import VerifiedTalmud.Catalog

namespace Talmud.AdditionalFast
open Catalog
set_option autoImplicit false

def fasts (a b : Nat) := (a+3+7=13 ∧ b=a+3)

theorem first (a b : Nat) (x : fasts a b) : a=3 ∧ b=6 ∧ b<7 := by
  unfold fasts at *
  grind

theorem majority (a b k : Nat) (x : fasts a b) (h : k≤7) : (b<k ↔ k=7) ∧ (b+k≥10 ↔ 4≤k) := by
  unfold fasts at *
  grind

end Talmud.AdditionalFast
