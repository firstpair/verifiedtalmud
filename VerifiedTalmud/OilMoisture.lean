import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:3:5. Judah reports a transferable-wetness criterion on behalf of the House of Hillel.
MODEL: For oil originally impure, transferable moisture entails wetness. Compare the plain moist criterion.
-/
namespace Talmud.OilMoisture
open Catalog

def enough (v : Person) (wet transfer : Prop) :=
  v=«rabbi-yehudah-b-ilai» ∧ wet ∧ transfer

theorem distinguish (w t : Prop) :
    (w ∧ ¬enough «rabbi-yehudah-b-ilai» w t) ↔ w ∧ ¬t := by
  simp [enough]; grind

theorem sameTest (w t : Prop) (h : t→w) :
    (w ↔ enough «rabbi-yehudah-b-ilai» w t) ↔ (w ↔ t) := by
  simp [enough]; grind

end Talmud.OilMoisture
