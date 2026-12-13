import VerifiedTalmud.Catalog

namespace Talmud.ReadingStarts
open Catalog
set_option autoImplicit false

def enough (p : Person) (start : Nat) :=
  (p = «rabbi-meir» ∧ start = 0) ∨ (p = «rabbi-yehudah-b-ilai» ∧ start ≤ 1) ∨ (p = «rabbi-yose-b-chalafta» ∧ start ≤ 2)

theorem unique (n : Nat) :
    (enough «rabbi-yehudah-b-ilai» n ∧ ¬enough «rabbi-meir» n) ↔ n=1 := by
  have a : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  have b : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  have c : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold enough
  grind

theorem nest (n : Nat) : (enough «rabbi-meir» n → enough «rabbi-yehudah-b-ilai» n) ∧ (enough «rabbi-yehudah-b-ilai» n → enough «rabbi-yose-b-chalafta» n) := by
  have a : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  have b : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  have c : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold enough
  grind

end Talmud.ReadingStarts
