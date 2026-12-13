import VerifiedTalmud.Catalog
/-! 115a:16. Count the specific prohibitions and the one common prohibition for the two cases of a pledged lower stone, with or without the upper stone. -/
namespace Talmud.PledgedMillstones
open Catalog

def count (p : Person) (upper : Bool) : Nat :=
  if p = «rav-huna» then 1 + 1 + (if upper then 1 else 0) else 0


theorem joint  :
    count «rav-huna» true = count «rav-huna» false + 1 ∧ count «rav-huna» true < 2 * count «rav-huna» false := by decide

theorem recover (u : Bool) (n : Nat) :
    count «rav-huna» u = n ↔ (n = 2 ∧ u = false) ∨ (n = 3 ∧ u = true) := by cases u <;> simp [count, eq_comm]

end Talmud.PledgedMillstones
