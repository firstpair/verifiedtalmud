import VerifiedTalmud.Catalog

namespace Talmud.ReversingWineOrder
open Catalog

/- SOURCE: Berakhot 51b:19–22.
MODELING: Separate the schools' orders in the single-cup postmeal setting and sanctification. Use a common relative ordering of the three blessings solely to test whether a uniform priority for wine can reproduce either pair of rulings. -/

def shammaiSchool (wine : Nat) (meal : Nat) (day : Nat) := wine<meal ∧ day<wine

def hillelSchool (wine : Nat) (meal : Nat) (day : Nat) := meal<wine ∧ wine<day

theorem noUniversalPriority (wine : Nat) (meal : Nat) (day : Nat) : (shammaiSchool wine meal day ∨ hillelSchool wine meal day) → ¬(wine<meal ∧ wine<day) ∧ ¬(day<wine ∧ meal<wine) := by
  unfold shammaiSchool hillelSchool at *
  grind

theorem whichPair (wine : Nat) (meal : Nat) (day : Nat) : (shammaiSchool wine meal day ∨ hillelSchool wine meal day) → (shammaiSchool wine meal day ↔ day<meal) ∧ (hillelSchool wine meal day ↔ meal<day) := by
  unfold shammaiSchool hillelSchool at *
  grind

end Talmud.ReversingWineOrder
