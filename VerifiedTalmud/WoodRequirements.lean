import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 22a:2-3. Rabbi Elazar son of Rabbi Shimon derives communal supply. Rabbi Elazar ben Shammua derives absence of prior ordinary use.
MODEL: Compare the tests each analogy supplies alone, with new private wood as a distinguishing case.
-/
namespace Talmud.WoodRequirements
open Catalog

def test (v : Person) (common fresh : Prop) := if v=«rabbi-elazar-b-shimon» then common else fresh

theorem separation (p f : Prop) :
    (test «rabbi-elazar-b-shamua» p f ∧ ¬test «rabbi-elazar-b-shimon» p f) ↔ f ∧ ¬p := by
  simp [test,«rabbi-elazar-b-shimon»,«rabbi-elazar-b-shamua»] at * <;> grind

theorem joint (p f : Prop) :
    (test «rabbi-elazar-b-shimon» p f ∧ test «rabbi-elazar-b-shamua» p f) ↔ ¬(test «rabbi-elazar-b-shimon» (¬p) f ∨ test «rabbi-elazar-b-shamua» p (¬f)) := by
  simp [test,«rabbi-elazar-b-shimon»,«rabbi-elazar-b-shamua»] at * <;> grind

end Talmud.WoodRequirements
