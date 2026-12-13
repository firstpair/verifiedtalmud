import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 75a:2. Rav Sheshet restricts asymmetric repayment to wheat lent without a fixed price.
MODEL: Compare monetary equivalents of the same quantity, using the common value in a tie.
-/
namespace Talmud.UnpricedWheatCap
open Catalog

def test (v : Person) (a b p : Nat) := v=«rav-sheshet» ∧ ((b≤a ∧ p=b) ∨ (a≤b ∧ p=a))

theorem criterion (a b p : Nat) (h : test «rav-sheshet» a b p) :
    a-p=a-b ∧ b-p=b-a := by
  simp [test] at * <;> grind

theorem boundary (a b p k : Nat) (h : test «rav-sheshet» a b p) :
    test «rav-sheshet» a (b+k) p ↔ k=0 ∨ a≤b := by
  simp [test] at * <;> grind

end Talmud.UnpricedWheatCap
