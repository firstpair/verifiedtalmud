import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 12a:16. Abaye reports his foster mother's preference for a sealed six over an unsealed eight.
MODEL: Follow the English interpretation in terms of retained volume. Losses measured after the same interval.
-/
namespace Talmud.SealedRetention
open Catalog

def prefers (speaker : Person) (unit sealedLoss openLoss : Nat) :=
  speaker = «abaye» ∧ 8*unit-openLoss < 6*unit-sealedLoss

theorem exactGap (u a b : Nat) (h : a≤6*u) (k : b≤8*u) :
    prefers «abaye» u a b ↔ a+2*u < b := by
  simp [prefers]; omega

theorem quarter (u a b : Nat) (h : prefers «abaye» u a b) :
    8*u < 4*b := by
  simp [prefers] at h; omega

theorem equalityFails (u a : Nat) :
    ¬ prefers «abaye» u a (a+2*u) := by
  simp [prefers]; omega

end Talmud.SealedRetention
