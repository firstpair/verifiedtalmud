import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 64b:16-17. Ḥanina expects an immediate sign. Assi cites Shmuel to challenge its necessity and the rejoinder distinguishes an exceptional case.
MODEL: Compare the proposed explanation of a later sign under immediate-evidence and exception-permitting tests, holding later observation fixed.
-/
namespace Talmud.DelayedEvidenceInference
open Catalog

def test (v : Person) (initial exceptionApplies : Prop) := v=«rabbi-chanina-b-chama» ∧ initial ∨ v=«rabbi-assi» ∧ (initial ∨ exceptionApplies)

theorem criterion (i e : Prop) :
    test «rabbi-assi» i e ∧ ¬test «rabbi-chanina-b-chama» i e ↔ e ∧ ¬i := by
  simp [test,«rabbi-chanina-b-chama»,«rabbi-assi»] at * <;> grind

theorem boundary (e : Prop) :
    (∀ i : Prop, test «rabbi-chanina-b-chama» i e ↔ test «rabbi-assi» i e) ↔ ¬e := by
  constructor
  · intro h
    simpa [test,«rabbi-chanina-b-chama»,«rabbi-assi»] using h False
  · intro h i
    simp [test,«rabbi-chanina-b-chama»,«rabbi-assi»,h]

end Talmud.DelayedEvidenceInference
