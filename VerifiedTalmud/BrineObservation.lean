import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 49b:11. Shimon cites an observation in Sidon and the reply rejects inference from an exceptional instance.
MODEL: Compare a single counterexample to a universal claim with a demand for a representative case. This is textual reasoning only.
-/
namespace Talmud.BrineObservation
open Catalog

def test (v : Person) (representativeRequired observed unusual : Prop) := v=«shimon-bar-yochai» ∧ observed ∧ (representativeRequired → ¬unusual)

theorem criterion (o u : Prop) :
    test «shimon-bar-yochai» False o u ∧ ¬test «shimon-bar-yochai» True o u ↔ o ∧ u := by
  simp [test] at * <;> grind

theorem boundary (o u : Prop) :
    (test «shimon-bar-yochai» False o u ↔ test «shimon-bar-yochai» True o u) ↔ (o → ¬u) := by
  simp [test] at * <;> grind

end Talmud.BrineObservation
