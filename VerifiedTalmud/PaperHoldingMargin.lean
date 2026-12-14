import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 78b:5. Rava’s extra holding margin faces a challenge from erased paper and a repaid note.
MODEL: Compare the two-letter blank-space test before and after imposing extra space. Hold overall paper size fixed and represent independent suitability to wrap the small vial as a flag.
-/
namespace Talmud.PaperHoldingMargin
open Catalog

def test (v : Person) (r : Prop) (b t m : Nat) := v=«rava» ∧ ((r ∨ t+m≤b))

theorem criterion (r : Prop) (b t m : Nat) :
    test «rava» r b t 0 ∧ ¬test «rava» r b t m ↔ ¬r ∧ t≤b ∧ b<t+m := by
  simp [test] at * <;> grind

theorem boundary (r : Prop) (b t m : Nat) (h : test «rava» r b t 0) :
    test «rava» r b t m ↔ r ∨ m≤b-t := by
  simp [test] at * <;> grind

end Talmud.PaperHoldingMargin
