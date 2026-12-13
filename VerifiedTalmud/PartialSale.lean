import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 5:3:2. Isaac asks about half sales after the small-animal inclusions in 5:3:1.
MODEL: Compare proportional and whole-item-only extensions of the head and feet clause. Count half shares.
-/
namespace Talmud.PartialSale
open Catalog

def includes (asker : Person) (proportional : Bool) (head : Nat) :=
  if asker = «rabbi-yitzhak» ∧ proportional then head else if head = 2 then 2 else 0

theorem diagnostic (n : Nat) (h : n ≤ 2) :
    includes «rabbi-yitzhak» true n ≠ includes «rabbi-yitzhak» false n ↔ n=1 := by
  simp [includes]; split <;> omega

theorem composable (p : Bool) :
    includes «rabbi-yitzhak» p 2 =
    includes «rabbi-yitzhak» p 1 + includes «rabbi-yitzhak» p 1 ↔ p = true := by
  cases p <;> decide

theorem forcesHalf (f : Nat → Nat) (rule : f 2 = includes «rabbi-yitzhak» true 2)
    (add : f 2 = f 1 + f 1) : f 1 = 1 := by
  simp [includes] at rule; omega

end Talmud.PartialSale
