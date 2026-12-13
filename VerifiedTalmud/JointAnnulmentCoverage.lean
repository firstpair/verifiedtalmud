import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 10:1:1-2. Father and husband must jointly annul and the teaching extends to outstanding earlier vows.
MODEL: Test the combined authority over present or carried-over vows, with confirmation as a bar.
-/
namespace Talmud.JointAnnulmentCoverage
open Catalog

def test (f h c : Prop) := f ∧ h ∧ ¬c

theorem criterion (f h c : Prop) :
    test f h c ∨ test h f c ↔ f ∧ h ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (f h c : Prop) :
    test True h c ∧ ¬test f h c ↔ h ∧ ¬f ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.JointAnnulmentCoverage
