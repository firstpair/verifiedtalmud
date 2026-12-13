import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 15b:6-7. Two chamber lists place the lamb room at different western corners.
MODEL: Test compatibility on a single north-south axis using Boolean orientation, with the option of a reversed second frame. The passage itself poses the contradiction.
-/
namespace Talmud.LambRoomCoordinates
open Catalog

def compatible (north reversed : Prop) := north ∧ ¬(north ↔ ¬reversed)

theorem criterion (n : Prop) :
    (∃ r : Prop, compatible n r) ↔ n := by
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · intro h
    exact ⟨True,by simp [compatible,h]⟩

theorem boundary (n r : Prop) (h : compatible n r) :
    ¬compatible n False ∧ r := by
  simp [compatible] at * <;> grind

end Talmud.LambRoomCoordinates
