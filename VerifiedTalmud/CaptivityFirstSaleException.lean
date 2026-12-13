import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:9:2. A special first-sale exclusion precedes the livelihood case brought before Rabbi Abbahu.
MODEL: Model the baseline redemption test and ask when a livelihood case l still falls outside it. Do not infer an operative exception from Rabbi Abbahu’s response.
-/
namespace Talmud.CaptivityFirstSaleException
open Catalog

def test (v : Person) (g l : Prop) (n : Nat) := v=«rabbi-abahu» ∧ (n=1 ∧ ¬g ∧ l)

theorem criterion (g : Prop) (n : Nat) (h : 0<n) :
    ¬test «rabbi-abahu» g True n ↔ g ∨ 2≤n := by
  simp [test] at * <;> grind

theorem boundary (g l : Prop) (n k : Nat) (h : test «rabbi-abahu» g l n) :
    test «rabbi-abahu» g l (n+k) ↔ k=0 := by
  simp [test] at * <;> grind

end Talmud.CaptivityFirstSaleException
