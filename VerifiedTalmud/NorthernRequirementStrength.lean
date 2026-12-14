import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 48b:1-4. The discussion separates a preferred northern location from invalidity elsewhere.
MODEL: Assume a directive applies to all cases under comparison. An additional textual ground makes compliance indispensable. Track fulfillment and retrospective validity separately.
-/
namespace Talmud.NorthernRequirementStrength
open Catalog

def test (n i f a : Prop) := (f ↔ n) ∧ (a ↔ n ∨ ¬i)

theorem criterion (n i f a : Prop) (h : test n i f a) :
    (a ∧ ¬f ↔ ¬n ∧ ¬i) ∧ (¬a → ¬f) := by
  simp [test] at * <;> grind

theorem boundary (n f a : Prop) :
    test n True f a ∧ test n False f a ↔ n ∧ f ∧ a := by
  simp [test] at * <;> grind

end Talmud.NorthernRequirementStrength
