import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 21b:5. The cited baraita distinguishes Rabbi Shimon’s minimal amount for lashes from his offering threshold.
MODEL: Use positive units per olive and consider only the quantity condition. The flag asks for the offering threshold. Do not resolve whether Rabbi Akiva generalizes this rule.
-/
namespace Talmud.OliveLiabilitySplit
open Catalog

def test (v : Person) (b : Prop) (x n : Nat) := v=«shimon-bar-yochai» ∧ (0<n ∧ 0<x ∧ (b → n≤x))

theorem criterion (x n : Nat) :
    test «shimon-bar-yochai» False x n ∧ ¬test «shimon-bar-yochai» True x n ↔ 0<x ∧ x<n := by
  simp [test] at * <;> grind

theorem boundary (x y n : Nat) (h : test «shimon-bar-yochai» False x n) (k : ¬test «shimon-bar-yochai» True x n) :
    test «shimon-bar-yochai» True (x+y) n ↔ n-x≤y := by
  simp [test] at * <;> grind

end Talmud.OliveLiabilitySplit
