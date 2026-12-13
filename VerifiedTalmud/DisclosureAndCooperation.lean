import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 14a:18-20. Rabbi Elazar supplies the shared status premise. The answer introduces disclosure and selective abstention.
MODEL: Assume a disputed case falls under that premise and an effective warning prompts abstention. Test compatibility with cooperation elsewhere.
-/
namespace Talmud.DisclosureAndCooperation
open Catalog

def test (v : Person) (d p w : Prop) := v=«rabbi-elazar-b-pedat» ∧ (¬(d ∧ p) ∨ w)

theorem criterion (d p w : Prop) (h : test «rabbi-elazar-b-pedat» d p w) (k : d ∧ p) :
    w ∧ ¬test «rabbi-elazar-b-pedat» d p False := by
  simp [test] at * <;> grind

theorem boundary (d p : Prop) :
    test «rabbi-elazar-b-pedat» d p True ∧ (¬test «rabbi-elazar-b-pedat» d p False ↔ d ∧ p) := by
  simp [test] at * <;> grind

end Talmud.DisclosureAndCooperation
