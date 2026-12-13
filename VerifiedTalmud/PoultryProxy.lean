import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 54b:3-4. Rabban Shimon ben Gamliel excludes poultry and fish. The objection to the first tanna applies the agent’s consultation rationale to both.
MODEL: Test only a uniform consultation criterion before later qualifications.
-/
namespace Talmud.PoultryProxy
open Catalog

def test (v : Person) (consults : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ¬consults

theorem joint (p f : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» p ∧ test «rabban-shimon-b-gamliel-(ii)» f) ↔ ¬(p ∨ f) := by
  simp [test] at * <;> grind

theorem asymmetry (p f : Prop) (h : p ↔ f) :
    ¬(¬test «rabban-shimon-b-gamliel-(ii)» p ∧ test «rabban-shimon-b-gamliel-(ii)» f) := by
  simp [test] at * <;> grind

end Talmud.PoultryProxy
