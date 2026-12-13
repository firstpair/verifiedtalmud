import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 63b:7. Naḥman cites Rabbah bar Avuh’s interpretation of an inescapable predicament involving a large marriage contract.
MODEL: Abstract the financial obstacle as an amount beyond available resources. Make no other claim about the parties or their choices.
-/
namespace Talmud.ContractExitConstraint
open Catalog

def test (v : Person) (contract assets : Nat) := v=«rav-nachman-b-yaakov» ∧ assets<contract

theorem criterion (c a k : Nat) (_h : test «rav-nachman-b-yaakov» c a) :
    ¬test «rav-nachman-b-yaakov» c (a+k) ↔ c-a≤k := by
  simp [test] at * <;> grind

theorem boundary (c a x y : Nat) (_h : test «rav-nachman-b-yaakov» c a) (_k : x≤c) :
    ¬test «rav-nachman-b-yaakov» (c-x) (a+y) ↔ c-a≤x+y := by
  simp [test] at * <;> grind

end Talmud.ContractExitConstraint
