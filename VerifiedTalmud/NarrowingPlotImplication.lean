import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 3:1:4. The discussion reasons from an allowed six-by-six plot through absence of overlapping work space and the weaker larger-area restriction.
MODEL: Test the two transfers separately. Adopt the reading with contact in the source case, without asserting either analogy universally.
-/
namespace Talmud.NarrowingPlotImplication
open Catalog

def test (base narrow large first second : Prop) := (first ∧ base → narrow) ∧ (second ∧ narrow → large)

theorem criterion (b n l a f : Prop) (h : test b n l a f) (q : b ∧ a ∧ f) :
    n ∧ l := by
  simp [test] at * <;> grind

theorem boundary (n a f : Prop) (h : test True n False a f) :
    (a → n ∧ ¬f) ∧ (f → ¬n ∧ ¬a) := by
  simp [test] at * <;> grind

end Talmud.NarrowingPlotImplication
