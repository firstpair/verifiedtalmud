import VerifiedTalmud.Catalog

namespace Talmud.FreshQuorum
open Catalog
set_option autoImplicit false

def repeatBlessing (p : Person) (d n : Nat) (f : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (1≤d ∧ d≤7 ∧ 10≤n ∧ f)

theorem newGuest (d n : Nat) : (repeatBlessing «rav-yehudah-b-yechezkel» d (n+1) True ∧ ¬ repeatBlessing «rav-yehudah-b-yechezkel» d (n+1) False ∧ n<10) ↔ 1≤d ∧ d≤7 ∧ n=9 := by
  unfold repeatBlessing at *
  grind

theorem loss (d n : Nat) (f : Prop) (h : repeatBlessing «rav-yehudah-b-yechezkel» d n f) : (¬ repeatBlessing «rav-yehudah-b-yechezkel» (d+1) (n-1) f) ↔ d=7 ∨ n=10 := by
  unfold repeatBlessing at *
  grind

end Talmud.FreshQuorum
