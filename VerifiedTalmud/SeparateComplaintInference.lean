import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 134a:13. Abaye reports a cause for failure to nurse followed by a prediction of restored feeding.
MODEL: Examine the internal narrative sequence only. Let f denote initial difficulty, c the reported initial cause, r its removal and s subsequent success. Treat the forecast as conditional, without giving clinical advice or endorsing the causal theory.
-/
namespace Talmud.SeparateComplaintInference
open Catalog

def test (v : Person) (f c r s : Prop) := v=«abaye» ∧ ((f → c) ∧ (c ∧ r → s))

theorem criterion (f c r s : Prop) (h : test «abaye» f c r s) (p : f) (q : ¬s) :
    c ∧ ¬r ∧ ¬test «abaye» f c True s := by
  simp [test] at * <;> grind

theorem boundary (f r s : Prop) :
    (test «abaye» f True r s ∧ test «abaye» f False r s ↔ ¬f ∧ (r → s)) := by
  simp [test] at * <;> grind

end Talmud.SeparateComplaintInference
