import VerifiedTalmud.Catalog
/-! 38b:8. After the first application, consider only time of day and the death of the owner for the three remaining applications. -/
namespace Talmud.PlacementAfterDeath
open Catalog

def permitted (p : Person) (night _dead : Bool) :=
  p = «rabbi-yochanan-b-napacha» && !night


theorem owner (night : Bool) :
    permitted «rabbi-yochanan-b-napacha» night false = permitted «rabbi-yochanan-b-napacha» night true := by cases night <;> decide

theorem time (n m a b : Bool) :
    permitted «rabbi-yochanan-b-napacha» n a = permitted «rabbi-yochanan-b-napacha» m b ↔ n = m := by cases n <;> cases m <;> cases a <;> cases b <;> decide

end Talmud.PlacementAfterDeath
