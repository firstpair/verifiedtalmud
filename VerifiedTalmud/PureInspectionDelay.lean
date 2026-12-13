import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 1:1:4. Tobi reports twenty-four hours in the name of Abbahu. Rav’s report uses cessation and a third report allows immediate return.
MODEL: Compare only the two delays after a pure inspection. Cessation is measured in elapsed hours.
-/
namespace Talmud.PureInspectionDelay
open Catalog

def test (v : Person) (cessation hours : Nat) := (v=«rebbi-tobi» ∧ hours≥24) ∨ (v=«rav» ∧ hours≥cessation)

theorem criterion (c h : Nat) :
    test «rebbi-tobi» c h ∧ ¬test «rav» c h ↔ 24≤h ∧ h<c := by
  simp [test,«rebbi-tobi»,«rav»] at * <;> grind

theorem boundary (c : Nat) :
    (∀ h, test «rebbi-tobi» c h ↔ test «rav» c h) ↔ c=24 := by
  constructor
  · intro h
    have a := h 24
    have b := h c
    simp [test,«rebbi-tobi»,«rav»] at * <;> omega
  · intro h k
    simp [test,«rebbi-tobi»,«rav»,h]

end Talmud.PureInspectionDelay
