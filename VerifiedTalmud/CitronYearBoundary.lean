import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 14b:2-4. Gamliel uses picking for the citron’s tithe year while Eliezer treats it like a tree in all respects.
MODEL: Assume a single common year boundary, formation no later than picking, and compare only tithe classification. Do not infer which rule Akiva followed.
-/
namespace Talmud.CitronYearBoundary
open Catalog

def later (v : Person) (formation picking start : Nat) :=
  start ≤ if v=«rabban-gamliel» then picking else formation

theorem gap (f p s : Nat) (h : f≤p) :
    ¬(later «rabban-gamliel» f p s ↔ later «rabbi-eliezer-b-hyrcanus» f p s) ↔ f<s ∧ s≤p := by
  simp [later,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»]; omega

theorem common (f p g q : Nat) :
    (∃ s, later «rabban-gamliel» f p s ∧ ¬later «rabbi-eliezer-b-hyrcanus» f p s ∧ later «rabban-gamliel» g q s ∧ ¬later «rabbi-eliezer-b-hyrcanus» g q s) ↔ max f g<min p q := by
  constructor
  · rintro ⟨s,h⟩; simp [later,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»] at h; omega
  · intro h; exact ⟨min p q,by simp [later,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»]; omega⟩

end Talmud.CitronYearBoundary
