import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 53b:12-13. Resh Lakish leaves open whether a secondary marriage-contract obligation can support the daughter’s claim.
MODEL: Compare primary liability alone with treating fallback responsibility as a sufficient connection. This is a model of the dilemma and does not decide it.
-/
namespace Talmud.YevamaDaughterDebate
open Catalog

def test (v : Person) (p f b : Prop) := v=«rabbi-shimon-b-lakish» ∧ (p ∨ b ∧ f)

theorem criterion (p f : Prop) :
    test «rabbi-shimon-b-lakish» p f True ∧ ¬test «rabbi-shimon-b-lakish» p f False ↔ ¬p ∧ f := by
  simp [test] at * <;> grind

theorem boundary (p f b : Prop) (h : ¬test «rabbi-shimon-b-lakish» p f b) (q : f) :
    ¬p ∧ ¬b ∧ test «rabbi-shimon-b-lakish» p f True := by
  simp [test] at * <;> grind

end Talmud.YevamaDaughterDebate
