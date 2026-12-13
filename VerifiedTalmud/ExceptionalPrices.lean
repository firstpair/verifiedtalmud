import VerifiedTalmud.Catalog
/-! 58b:3. EXPLANATION Judah gives two distinct reasons for three exceptions to the ordinary pricing rule. -/
namespace Talmud.ExceptionalPrices
open Catalog

inductive Item where | scroll | pearl | animal deriving DecidableEq
def pairable (p : Person) (x : Item) := p = «rabbi-yehudah-b-ilai» ∧ (x = .pearl ∨ x = .animal)

theorem unique (x : Item) : ¬pairable «rabbi-yehudah-b-ilai» x ↔ x = .scroll := by cases x <;> simp [pairable]

theorem equalReason (x y : Item) (h : x ≠ y) :
    (pairable «rabbi-yehudah-b-ilai» x ↔ pairable «rabbi-yehudah-b-ilai» y) ↔
    (x = .pearl ∧ y = .animal) ∨ (x = .animal ∧ y = .pearl) := by
  cases x <;> cases y <;> simp_all [pairable]

end Talmud.ExceptionalPrices
