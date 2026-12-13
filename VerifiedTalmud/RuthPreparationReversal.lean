import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 113b:5-6. The interpretation compares Naomi’s prescribed order with Ruth’s actual order of preparation and descent.
MODEL: Let p be the prescribed preparation and q its actual time, aligning the descent at d in both orderings to isolate the change. Measure in discrete stages without assigning dates.
-/
namespace Talmud.RuthPreparationReversal
open Catalog

def test (v w : Person) (p d q : Nat) := v=«ruth» ∧ w=«naomi» ∧ (p<d ∧ d<q)

theorem criterion (p d q : Nat) (h : test «ruth» «naomi» p d q) :
    2≤q-p ∧ q-p=(d-p)+(q-d) := by
  simp [test,«ruth»,«naomi»] at * <;> grind

theorem boundary (p d q k : Nat) (h : test «ruth» «naomi» p d q) :
    test «ruth» «naomi» p (d+k) q ↔ k<q-d := by
  simp [test,«ruth»,«naomi»] at * <;> grind

end Talmud.RuthPreparationReversal
