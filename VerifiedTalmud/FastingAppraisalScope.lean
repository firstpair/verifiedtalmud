import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 11b:2-3. Reish Lakish’s general praise of fasting is followed by a restriction for a scholar because study suffers.
MODEL: Test the apparent tension only. Let p record praise, s the scholar case and a permission. Hold the scholastic loss in the passage fixed. No inference from praise to permission is assumed.
-/
namespace Talmud.FastingAppraisalScope
open Catalog

def test (v : Person) (p s a : Prop) := v=«rabbi-shimon-b-lakish» ∧ (p ∧ (s → ¬a))

theorem criterion (p s a : Prop) (h : test «rabbi-shimon-b-lakish» p s a) (k : s) :
    ¬(p → a) ∧ ¬test «rabbi-shimon-b-lakish» p s True := by
  simp [test] at * <;> grind

theorem boundary (p s : Prop) :
    test «rabbi-shimon-b-lakish» p s True ∧ test «rabbi-shimon-b-lakish» p s False ↔ p ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.FastingAppraisalScope
