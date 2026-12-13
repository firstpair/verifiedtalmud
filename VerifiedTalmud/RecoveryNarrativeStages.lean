import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 107b:17. The narrative successively marks aging, illness and recovery with Abraham, Jacob and Elisha.
MODEL: Use strictly ordered narrative milestones on a relative timeline, not a chronology of medical history. Each name selects the milestone attributed to that figure.
-/
namespace Talmud.RecoveryNarrativeStages
open Catalog

def test (v : Person) (a j e q : Nat) := a<j ∧ j<e ∧ (v=«abraham» ∧ a≤q ∨ v=«jacob» ∧ j≤q ∨ v=«elisha» ∧ e≤q)

theorem criterion (a j e q : Nat) (h : test «elisha» a j e q) :
    test «abraham» a j e q ∧ test «jacob» a j e q ∧ a+2≤q := by
  simp [test,«abraham»,«jacob»,«elisha»] at * <;> grind

theorem boundary (a j e q : Nat) (h : test «abraham» a j e q) :
    test «jacob» a j e q ∧ ¬test «elisha» a j e q ↔ j≤q ∧ q<e := by
  simp [test,«abraham»,«jacob»,«elisha»] at * <;> grind

end Talmud.RecoveryNarrativeStages
