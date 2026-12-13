import VerifiedTalmud.Catalog
/-! 34a:3. INFERENCE Count qualifying entrances by marking the habitual entrance true and each other entrance false. -/
namespace Talmud.DoorwayUsage
open Catalog

def obligations (p : Person) (doors : List Bool) :=
  if p = «rav-huna» ∨ p = «rav-pappa» then doors.length else doors.count true

theorem double (a b : Bool) :
    obligations «rav-huna» [a,b] = obligations «rav-huna» [a] + obligations «rav-huna» [b] := by
  simp [obligations]

theorem four (doors : List Bool) (size : doors.length = 4) (habit : doors.count true = 1) :
    obligations «rav-pappa» doors = 4 ∧ obligations «rav-pappa» doors - doors.count true = 3 := by
  simp [obligations,size,habit]

end Talmud.DoorwayUsage
