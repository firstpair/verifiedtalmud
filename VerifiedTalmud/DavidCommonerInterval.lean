import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:2:22. Rav Huna assigns David commoner status for the six months of flight before Absalom for the offering in question.
MODEL: Use half-open month intervals to compare dates covered by this report. No status outside the episode is inferred.
-/
namespace Talmud.DavidCommonerInterval
open Catalog

def test (v : Person) (pursuer : Person) (start date : Nat) := v=«king-david» ∧ pursuer=«absalom» ∧ start≤date ∧ date<start+6

theorem criterion (d x : Nat) :
    (∃ s, test «king-david» «absalom» s d ∧ test «king-david» «absalom» s (d+x)) ↔ x<6 := by
  constructor
  · rintro ⟨s,a,b⟩
    simp [test] at * <;> omega
  · intro h
    exact ⟨d,by simp [test],by simp [test,h]⟩

theorem boundary (d s : Nat) :
    test «king-david» «absalom» s d ∧ test «king-david» «absalom» s (d+5) ↔ s=d := by
  simp [test,«king-david»,«absalom»] at * <;> grind

end Talmud.DavidCommonerInterval
