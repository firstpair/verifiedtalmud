import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:1:19. Zeira cites the tie between appearing and bringing. Yose tests the possibility of an agent against an exemption.
MODEL: Compare requiring personal capacity with allowing a proxy to substitute, holding other qualifications fixed. Use only the opening argument.
-/
namespace Talmud.AppearanceAgentInference
open Catalog

def test (v : Person) (proxy possible agent : Prop) := v=«rav-zera» ∧ (possible ∨ proxy ∧ agent)

theorem criterion (p a : Prop) :
    test «rav-zera» True p a ∧ ¬test «rav-zera» False p a ↔ ¬p ∧ a := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) :
    (∀ a : Prop, test «rav-zera» True p a ↔ test «rav-zera» False p a) ↔ p := by
  constructor
  · intro h
    simpa [test] using (h True).mp (by simp [test])
  · intro h a
    simp [test,h]

end Talmud.AppearanceAgentInference
