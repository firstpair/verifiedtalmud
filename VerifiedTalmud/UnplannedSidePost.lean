import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 15a:1-3. Abaye and Rava dispute the unplanned post only given prior reliance.
MODEL: Consider an otherwise satisfactory accidental post. Previous reliance and original intent are distinct. The partition analogy is only a suggestion.
-/
namespace Talmud.UnplannedSidePost
open Catalog

def test (v : Person) (r i : Prop) := r ∧ (v=«abaye» ∨ v=«rava» ∧ i)

theorem criterion (r i : Prop) :
    test «abaye» r i ∧ ¬test «rava» r i ↔ r ∧ ¬i := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (r i : Prop) :
    (test «rava» r i ↔ test «rava» (¬r) i) ↔ ¬i := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.UnplannedSidePost
