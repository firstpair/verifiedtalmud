import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 30a:9. David’s proposed extra day is refused because Solomon’s reign has arrived.
MODEL: Use an immediate succession and exclusive end dates. Assume no overlap and test nonnegative extensions.
-/
namespace Talmud.SuccessionNonOverlap
open Catalog

def test (v w : Person) (e s k : Nat) := v=«king-david» ∧ w=«king-solomon» ∧ e+k≤s

theorem criterion (e k : Nat) :
    test «king-david» «king-solomon» e e k ↔ k=0 := by
  simp [test,«king-david»,«king-solomon»] at * <;> grind

theorem boundary (e s k : Nat) (h : test «king-david» «king-solomon» e s 0) :
    test «king-david» «king-solomon» e s k ↔ k≤s-e := by
  simp [test,«king-david»,«king-solomon»] at * <;> grind

end Talmud.SuccessionNonOverlap
