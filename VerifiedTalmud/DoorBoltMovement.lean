import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 17:1:4. Rabbi Yehoshua describes rehanging a bolt from door to door. Rabbi Tarfon allows moving it like another implement in the courtyard.
MODEL: Compare the acts explicitly covered in the same courtyard, without resolving proposed eruv or chronological qualifications. Limit the first description to direct rehanging.
-/
namespace Talmud.DoorBoltMovement
open Catalog

def test (v : Person) (inside fromDoor toDoor : Prop) := inside ∧ (v=«rabbi-yehoshua-b-hananyah» ∧ fromDoor ∧ toDoor ∨ v=«rabbi-tarfon»)

theorem criterion (i f t : Prop) :
    test «rabbi-tarfon» i f t ∧ ¬test «rabbi-yehoshua-b-hananyah» i f t ↔ i ∧ (¬f ∨ ¬t) := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabbi-tarfon»] at * <;> grind

theorem boundary (i f t : Prop) :
    test «rabbi-yehoshua-b-hananyah» i f t ↔ test «rabbi-yehoshua-b-hananyah» i f True ∧ test «rabbi-yehoshua-b-hananyah» i True t := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabbi-tarfon»] at * <;> grind

end Talmud.DoorBoltMovement
