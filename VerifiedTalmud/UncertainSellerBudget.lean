import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 103b:10. Rabbi Tarfon permits leaving one price between the two possible sellers while Rabbi Akiva requires paying each one.
MODEL: Compare the needed funds in the purchase example without deciding who the seller was or which pious man was involved.
-/
namespace Talmud.UncertainSellerBudget
open Catalog

def test (v : Person) (p b : Nat) := v=«rabbi-tarfon» ∧ p≤b ∨ v=«rabbi-akiva» ∧ p+p≤b

theorem criterion (p b : Nat) :
    test «rabbi-tarfon» p b ∧ ¬test «rabbi-akiva» p b ↔ p≤b ∧ b-p<p := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem boundary (p b k : Nat) (h : test «rabbi-tarfon» p b) :
    test «rabbi-akiva» p (b+k) ↔ p-(b-p)≤k := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.UncertainSellerBudget
