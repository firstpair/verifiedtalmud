import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 56b:7-8. The objection pairs the same verbal form for Solomon and Joshua to challenge a mere intention reading.
MODEL: Test uniform interpretation of the verb in these two passages, taking Joshua’s building as the control. This is the objection alone, before later responses.
-/
namespace Talmud.SolomonJoshuaParallel
open Catalog

def test (v : Person) (intentOnly built : Prop) := (v=«king-solomon» ∨ v=«joshua») ∧ (built ↔ ¬intentOnly)

theorem criterion (i s j : Prop) (h : test «king-solomon» i s) (k : test «joshua» i j) :
    (s ↔ j) ∧ (j → ¬i) := by
  simp [test,«king-solomon»,«joshua»] at * <;> grind

theorem boundary (i j : Prop) :
    test «king-solomon» i False ∧ test «joshua» j True ↔ i ∧ ¬j := by
  simp [test,«king-solomon»,«joshua»] at * <;> grind

end Talmud.SolomonJoshuaParallel
