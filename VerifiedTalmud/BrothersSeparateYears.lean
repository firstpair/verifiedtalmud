import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 28a:7-9. Rava distinguishes three separate annual testimonies from a single combined possession claim for refutation.
MODEL: Count complete annual pairs with a common fourth witness. Assume each brother covers just his year. External refutation is a separate requirement not inferred here.
-/
namespace Talmud.BrothersSeparateYears
open Catalog

def test (v : Person) (s : Prop) (b n : Nat) := v=«rava» ∧ (b≤3 ∧ (s ∧ n=b ∨ ¬s ∧ n=0))

theorem criterion (s : Prop) (b n : Nat) (h : test «rava» s b n) :
    n=3 ↔ s ∧ b=3 := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (b n : Nat) (h : test «rava» s b n) :
    test «rava» (¬s) b n ↔ b=0 := by
  simp [test] at * <;> grind

end Talmud.BrothersSeparateYears
