import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 75b:7. Rabbi Shimon describes a loss exceeding the lender’s gain.
MODEL: Use comparable natural units only to analyze the inequality, not to assign a price to punishment or desecration.
-/
namespace Talmud.InterestNetLoss
open Catalog

def test (v : Person) (g l : Nat) := v=«shimon-bar-yochai» ∧ (g<l)

theorem criterion (g l h k : Nat) (q : test «shimon-bar-yochai» g l) (p : test «shimon-bar-yochai» h k) :
    test «shimon-bar-yochai» (g+h) (l+k) ∧ (l+k)-(g+h)≥2 := by
  simp [test] at * <;> grind

theorem boundary (g l r : Nat) :
    ¬test «shimon-bar-yochai» (g+r) l ↔ l-g≤r := by
  simp [test] at * <;> grind

end Talmud.InterestNetLoss
