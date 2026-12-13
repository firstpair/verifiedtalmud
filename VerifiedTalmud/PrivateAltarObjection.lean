import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 116b:6. Abaye questions the appeal to Elazar ben Shammua’s analogy between altar and wood in light of the private altar concession.
MODEL: Test a blanket condition of no previous private use against a restricted condition with the concession. This models the objection alone.
-/
namespace Talmud.PrivateAltarObjection
open Catalog

def test (v : Person) (teacher : Person) (concession privateSite previouslyUsed : Prop) := v=«abaye» ∧ teacher=«rabbi-elazar-b-shamua» ∧ (¬previouslyUsed ∨ concession ∧ privateSite)

theorem criterion (p u : Prop) :
    test «abaye» «rabbi-elazar-b-shamua» True p u ∧ ¬test «abaye» «rabbi-elazar-b-shamua» False p u ↔ p ∧ u := by
  simp [test,«abaye»,«rabbi-elazar-b-shamua»] at * <;> grind

theorem boundary (p : Prop) :
    (∀ u : Prop, test «abaye» «rabbi-elazar-b-shamua» True p u ↔ test «abaye» «rabbi-elazar-b-shamua» False p u) ↔ ¬p := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h u
    simp [test,h]

end Talmud.PrivateAltarObjection
