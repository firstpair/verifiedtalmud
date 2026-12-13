import VerifiedTalmud.Catalog
/-! 33a:8. Ravina’s second case in whole handbreadths, with all vertical and location conditions held fixed. -/
namespace Talmud.BasketAddsWidth
open Catalog

def completes (p : Person) (tree basket : Nat) := p = «ravina-(i)» ∧ tree < 4 ∧ 4 ≤ tree + basket


theorem minimum (t b : Nat) :
    completes «ravina-(i)» t b ↔ 0 < 4 - t ∧ 4 - t ≤ b := by simp [completes]; omega

theorem margin (t b : Nat) :
    completes «ravina-(i)» t b ∧ ¬completes «ravina-(i)» t (b - 1) ↔ t < 4 ∧ t + b = 4 := by simp [completes]; omega

end Talmud.BasketAddsWidth
