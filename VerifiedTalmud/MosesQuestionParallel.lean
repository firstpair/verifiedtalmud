import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 44a:15. Moses supplies a parallel to Joshua’s question but the discussion turns to Joshua’s wish to have remained across the Jordan.
MODEL: Test whether either feature singles out Joshua’s speech relative to Moses. Limit comparisons to the evidence actually cited.
-/
namespace Talmud.MosesQuestionParallel
open Catalog

def test (v w : Person) (q r p : Prop) := v=«moses» ∧ w=«joshua» ∧ ((q ∧ ¬p) ∨ r)

theorem criterion (q r : Prop) :
    test «moses» «joshua» q r False ∧ ¬test «moses» «joshua» q r True ↔ q ∧ ¬r := by
  simp [test,«moses»,«joshua»] at * <;> grind

theorem boundary (q r : Prop) (q1 : test «moses» «joshua» q r True) :
    test «moses» «joshua» False r True ∧ ¬test «moses» «joshua» q False True := by
  simp [test,«moses»,«joshua»] at * <;> grind

end Talmud.MosesQuestionParallel
