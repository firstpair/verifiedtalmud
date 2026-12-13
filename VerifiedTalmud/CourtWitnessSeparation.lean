import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 12a:12. Akiva requires trial before another court where the original court witnessed the event.
MODEL: Treat court identity as a whole and prior trial as a separate prerequisite. Do not infer a rule about overlapping membership.
-/
namespace Talmud.CourtWitnessSeparation
open Catalog

def test (v : Person) (witnessCourt hearingCourt hearing decision : Nat) := v=«rabbi-akiva» ∧ witnessCourt≠hearingCourt ∧ hearing≤decision

theorem criterion (w h t d : Nat) (_h : test «rabbi-akiva» w h t d) (k : Nat) :
    test «rabbi-akiva» w h (t+k) d ↔ k≤d-t := by
  simp [test] at * <;> grind

theorem boundary (w t d : Nat) :
    (∃ h, test «rabbi-akiva» w h t d) ↔ t≤d := by
  constructor
  · rintro ⟨h,k⟩
    exact k.2.2
  · intro h
    exact ⟨w+1,by simp [test,h]⟩

end Talmud.CourtWitnessSeparation
