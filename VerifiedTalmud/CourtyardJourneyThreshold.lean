import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 94b:13. Yose the Galilean contrasts a journey of days with being outside the courtyard threshold.
MODEL: Compare two possible minimum durations in days against the location reading. A traveler must already be outside in both comparisons.
-/
namespace Talmud.CourtyardJourneyThreshold
open Catalog

def test (v : Person) (location outside : Prop) (days minimum : Nat) := v=«rabbi-yose-hagelili» ∧ outside ∧ (location ∨ minimum≤days)

theorem criterion (o : Prop) (d : Nat) :
    test «rabbi-yose-hagelili» True o d 2 ∧ ¬test «rabbi-yose-hagelili» False o d 2 ∧ ¬test «rabbi-yose-hagelili» False o d 3 ↔ o ∧ d<2 := by
  simp [test] at * <;> grind

theorem boundary (o : Prop) (d : Nat) :
    test «rabbi-yose-hagelili» False o d 2 ∧ ¬test «rabbi-yose-hagelili» False o d 3 ↔ o ∧ d=2 := by
  simp [test] at * <;> grind

end Talmud.CourtyardJourneyThreshold
