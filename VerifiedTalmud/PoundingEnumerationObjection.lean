import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 74a:1. Rava invokes the count of thirty-nine while the suggestion of substitution motivates the return to Abaye’s explanation.
MODEL: Compare a list changed by adding a items and dropping d existing ones. Assume no duplicate entries. Test only the numerical constraint without identifying which practices are essential.
-/
namespace Talmud.PoundingEnumerationObjection
open Catalog

def test (v w : Person) (k d : Nat) := v=«rava» ∧ w=«abaye» ∧ (d≤39 ∧ 39-d+k=39)

theorem criterion (k d : Nat) :
    test «rava» «abaye» k d ↔ k=d ∧ k≤39 := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (d : Nat) :
    test «rava» «abaye» 1 d ↔ d=1 := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.PoundingEnumerationObjection
