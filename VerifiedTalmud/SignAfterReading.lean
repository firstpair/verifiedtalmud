import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 10:1:10. Rav Huna requires witnesses to read the text before signing below.
MODEL: Order two readings independently and test a common signing time in discrete units.
-/
namespace Talmud.SignAfterReading
open Catalog

def test (v : Person) (a b s : Nat) := v=«rav-huna» ∧ (a<s ∧ b<s)

theorem criterion (a b s : Nat) (h : test «rav-huna» a b s) :
    ¬test «rav-huna» a b (s-1) ↔ a+1=s ∨ b+1=s := by
  simp [test] at * <;> grind

theorem boundary (a b s : Nat) (h : a≤b) :
    test «rav-huna» a b s ↔ b<s := by
  simp [test] at * <;> grind

end Talmud.SignAfterReading
