import VerifiedTalmud.Catalog

namespace Talmud.DefamationReading
open Catalog
set_option autoImplicit false

def fine (c : Prop) (a b : Nat) := (a=100 ∧ (c → b=100) ∧ (¬c → b=0))

theorem gap (c : Prop) (a b : Nat) (h : fine c a b) : (a=b ↔ c) ∧ b≤a := by
  unfold fine at *
  by_cases k : c <;> simp [k] at * <;> omega

theorem difference (c : Prop) (a b : Nat) (x : fine c a b) : a-b=100 ↔ ¬c := by
  unfold fine at *
  by_cases k : c <;> simp [k] at * <;> omega

end Talmud.DefamationReading
