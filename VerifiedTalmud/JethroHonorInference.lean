import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 63b:21. Nehemiah argues from the honor credited to Jethro to the stronger hosting case.
MODEL: Use ordered hospitality ranks and an inclusive recognition threshold to expose the monotonicity premise. No actual scores suggested.
-/
namespace Talmud.JethroHonorInference
open Catalog

def test (v : Person) (precedent : Person) (rank threshold : Nat) := v=«rabbi-nehemiyah» ∧ precedent=«yitro» ∧ threshold≤rank

theorem criterion (j h : Nat) :
    (∀ t, test «rabbi-nehemiyah» «yitro» j t → test «rabbi-nehemiyah» «yitro» h t) ↔ j≤h := by
  constructor
  · intro k
    exact (k j ⟨rfl,rfl,Nat.le_refl _⟩).2.2
  · intro k t
    simp [test] <;> omega

theorem boundary (j h t : Nat) (_k : test «rabbi-nehemiyah» «yitro» j t) (_l : ¬test «rabbi-nehemiyah» «yitro» h t) :
    h<j := by
  simp [test,«rabbi-nehemiyah»,«yitro»] at * <;> grind

end Talmud.JethroHonorInference
