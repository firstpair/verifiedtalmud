import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:3:29. Standing water on the ground is assigned forty seah or in Nehemiah’s formulation a Shihin amphora.
MODEL: Compare the numerical measures in a common unit of whole seah. Keep the amphora size unknown. No safety claim is made.
-/
namespace Talmud.GroundWaterMeasures
open Catalog

def test (v : Person) (amphora : Prop) (capacity volume : Nat) := v=«rabbi-nehemiyah» ∧ (amphora ∧ capacity≤volume ∨ ¬amphora ∧ 40≤volume)

theorem criterion (c v : Nat) :
    test «rabbi-nehemiyah» True c v ∧ ¬test «rabbi-nehemiyah» False c v ↔ c≤v ∧ v<40 := by
  simp [test] at * <;> grind

theorem boundary (c : Nat) :
    (∀ v, test «rabbi-nehemiyah» True c v ↔ test «rabbi-nehemiyah» False c v) ↔ c=40 := by
  constructor
  · intro h
    have a := h c
    have b := h 40
    simp [test] at * <;> omega
  · intro h v
    simp [test,h]

end Talmud.GroundWaterMeasures
