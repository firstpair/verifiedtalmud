import VerifiedTalmud.Catalog
/-! 114a:6. Model the two thresholds in Rabbi Yose’s comparison. The saddle rule is inferred by analogy. -/
namespace Talmud.SaddleStain
open Catalog

def stain (p : Person) (careful : Bool) (n : Nat) := p = «rabbi-yose-b-chalafta» ∧ (if careful then 1 else 2) ≤ n
theorem distinguish (n : Nat) : (stain «rabbi-yose-b-chalafta» true n ∧ ¬ stain «rabbi-yose-b-chalafta» false n) ↔ n = 1 := by
  simp [stain]; omega
theorem infer (n : Nat) (oneOrTwo : n = 1 ∨ n = 2)
    (noStricter : ∀ k, n ≤ k → stain «rabbi-yose-b-chalafta» false k) : n = 2 := by
  have := noStricter n (Nat.le_refl n)
  simp [stain] at this; omega

end Talmud.SaddleStain
