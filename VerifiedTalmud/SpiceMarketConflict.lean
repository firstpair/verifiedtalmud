import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 13b:11-13. Rav Huna’s marketplace permission is reconciled with the restriction by distinguishing spices from fruit.
MODEL: Track public display, factoring in the stated exception for fruit on the eve of the final festival day for its honor. Ordinary festival needs are assumed.
-/
namespace Talmud.SpiceMarketConflict
open Catalog

def test (v : Person) (s e h : Prop) := v=«rav-huna» ∧ (s ∨ e ∧ h)

theorem criterion (s e h : Prop) :
    test «rav-huna» s e h ∧ ¬test «rav-huna» False e h ↔ s ∧ (¬e ∨ ¬h) := by
  simp [test] at * <;> grind

theorem boundary (s e h : Prop) (q : test «rav-huna» s e h) :
    test «rav-huna» s (¬e) (¬h) ↔ s := by
  simp [test] at * <;> grind

end Talmud.SpiceMarketConflict
