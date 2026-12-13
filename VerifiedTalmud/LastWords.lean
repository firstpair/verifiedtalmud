import VerifiedTalmud.Catalog

namespace Talmud.LastWords
open Catalog
set_option autoImplicit false

def candidate (p : Person) (i : Nat) (w : Prop) (n : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (w ∧ i<n)

theorem known (i j : Nat) (a b : Prop) (n : Nat) (x : candidate «rav-yehudah-b-yechezkel» i a n) (y : candidate «rav-yehudah-b-yechezkel» j b n) (h : i<j) : candidate «rav-yehudah-b-yechezkel» i a j ∧ ¬ candidate «rav-yehudah-b-yechezkel» j b i ∧ ¬ candidate «rav-yehudah-b-yechezkel» n True n := by
  unfold candidate at *
  grind

theorem identity (i j : Nat) (a b : Prop) (n : Nat) (x : candidate «rav-yehudah-b-yechezkel» i a n ∨ candidate «rav-yehudah-b-yechezkel» j b n) (y : ¬a) : b ∧ j<n ∧ candidate «rav-yehudah-b-yechezkel» j b n := by
  unfold candidate at *
  grind

end Talmud.LastWords
