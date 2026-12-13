import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 151b:8-11. Rava invokes expectation of death. Rav Huna son of Rav Yehoshua instead reads the cases as distributions of all property.
MODEL: Fix death after instructions without formal acquisition and model just the stated exception.
-/
namespace Talmud.BequestReserve
open Catalog

def test (v : Person) (total gift : Nat) := gift≤total ∧ (v=«rava» ∨ total=gift)

theorem retention (n g : Nat) :
    (test «rava» n g ∧ ¬test «rav-huna-b-r-yehoshua» n g) ↔ g<n := by
  simp [test,«rava»,«rav-huna-b-r-yehoshua»] at * <;> omega

theorem complete (n g k : Nat) (h : test «rava» n g) :
    test «rav-huna-b-r-yehoshua» n (g+k) ↔ k=n-g := by
  simp [test,«rava»,«rav-huna-b-r-yehoshua»] at * <;> omega

end Talmud.BequestReserve
