import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 10a:12-13. The explanation of Reish Lakish’s substitute language traces a chain to a Divine Name left without an offering.
MODEL: Represent the specific risk by a literal formula, the possibility of naming God first and interruption before the offering word. This is a path of possible failure, not a prediction of actual speech.
-/
namespace Talmud.SubstituteSpeechSafeguard
open Catalog

def test (v : Person) (l n i : Prop) := v=«rabbi-shimon-b-lakish» ∧ (l ∧ n ∧ i)

theorem criterion (n i : Prop) :
    test «rabbi-shimon-b-lakish» True n i ∧ ¬test «rabbi-shimon-b-lakish» False n i ↔ n ∧ i := by
  simp [test] at * <;> grind

theorem boundary (l n : Prop) :
    (∀ i : Prop, ¬test «rabbi-shimon-b-lakish» l n i) ↔ ¬l ∨ ¬n := by
  constructor
  · intro h
    have := h True
    simp [test] at * <;> grind
  · simp [test] at * <;> grind

end Talmud.SubstituteSpeechSafeguard
