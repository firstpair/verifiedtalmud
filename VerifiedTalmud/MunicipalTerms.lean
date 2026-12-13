import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 112a:7-9. Rava distinguishes residents at thirty days from townspeople at twelve months. A vow illustrates both classes.
MODEL: Represent the actual twelve-month date as a parameter after day thirty. No fixed month length.
-/
namespace Talmud.MunicipalTerms
open Catalog

def test (v : Person) (townspeople : Bool) (year days : Nat) := v=«rava» ∧ (if townspeople then year else 30)≤days

theorem window (y d : Nat) :
    (test «rava» false y d ∧ ¬test «rava» true y d) ↔ 30≤d ∧ d<y := by
  simp [test] at * <;> omega

theorem advance (y d n : Nat) (h : test «rava» false y d) :
    (test «rava» false y (d+n) ∧ test «rava» true y (d+n)) ↔ y-d≤n := by
  simp [test] at * <;> omega

end Talmud.MunicipalTerms
