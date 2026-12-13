import VerifiedTalmud.Catalog

namespace Talmud.LeftHandCases
open Catalog

/- SOURCE: Menachot 10b:1.
MODELING: Abaye adduces Shimon’s baraita on left-handed receipt and sprinkling. Count objections under the anonymous right-hand rule which Shimon removes, one per affected stage. -/

def leftHandCases (p : Person) (receiptLeft : Nat) (sprinkleLeft : Nat) (removed : Nat) := p=«shimon-bar-yochai» ∧ (receiptLeft≤1 ∧ sprinkleLeft≤1 ∧ removed=receiptLeft+sprinkleLeft)

theorem criterion (receiptLeft : Nat) (sprinkleLeft : Nat) (removed : Nat) (h : leftHandCases «shimon-bar-yochai» receiptLeft sprinkleLeft removed) : removed=2 ↔ receiptLeft=1 ∧ sprinkleLeft=1 := by
  unfold leftHandCases at *
  grind

theorem consequence (receiptLeft : Nat) (sprinkleLeft : Nat) (removed : Nat) (h : leftHandCases «shimon-bar-yochai» receiptLeft sprinkleLeft removed) : removed=1 ↔ receiptLeft≠sprinkleLeft := by
  unfold leftHandCases at *
  grind

end Talmud.LeftHandCases
