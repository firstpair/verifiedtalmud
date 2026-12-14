import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 81b:3. The concession for divorce from betrothal challenges an interpretation based on observed relations.
MODEL: Keep lack of a second requirement in the betrothal case fixed. Test whether equal evidence entails equal treatment when marriage requires another document.
-/
namespace Talmud.BetrothalEvidenceChallenge
open Catalog

def test (e m t : Prop) := (e → (m ↔ t)) ∧ ¬t

theorem criterion (e m : Prop) :
    test e m False ↔ ¬e ∨ ¬m := by
  simp [test] at * <;> grind

theorem boundary (m t : Prop) (q : test True m t) :
    ¬m ∧ ¬test True True t ∧ test False True t := by
  simp [test] at * <;> grind

end Talmud.BetrothalEvidenceChallenge
