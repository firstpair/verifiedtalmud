import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 72b:8-10. Rabbi Elazar’s sprinkling inference uses permission to touch teruma rather than to eat tithe.
MODEL: Compare an immersed person awaiting sunset and the proposed beneficiary of the inference. A valid precedent transfers when any relevant permission enjoyed by the precedent is also enjoyed by the second person.
-/
namespace Talmud.SprinklingComparison
open Catalog

def test (v : Person) (p t b : Prop) := v=«rabbi-elazar-b-pedat» ∧ (p ∧ (t → b))

theorem criterion (p t b : Prop) :
    test «rabbi-elazar-b-pedat» p False b ∧ ¬test «rabbi-elazar-b-pedat» p True t ↔ p ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (p t b c : Prop) (h : test «rabbi-elazar-b-pedat» p t b) (q : test «rabbi-elazar-b-pedat» p b c) :
    test «rabbi-elazar-b-pedat» p t c ∧ (¬c → ¬t) := by
  simp [test] at * <;> grind

end Talmud.SprinklingComparison
