import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 140b:11. Rabbi Elazar confines Rabbi Eliezer’s contested obligation to the male kore.
MODEL: Compare the rejected extension to all male birds with the narrow account. Test disagreement with the sages, not positive obligations for other classes.
-/
namespace Talmud.MaleBirdDisputeScope
open Catalog

def test (v w : Person) (r m k : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (m ∧ (r ∨ k))

theorem criterion (m k : Prop) :
    test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» True m k ∧ ¬test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» False m k ↔ m ∧ ¬k := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (r m : Prop) :
    test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» r m True ∧ ¬test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» r m False ↔ m ∧ ¬r := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.MaleBirdDisputeScope
