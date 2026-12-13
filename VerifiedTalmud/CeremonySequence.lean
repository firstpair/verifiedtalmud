import VerifiedTalmud.Catalog

namespace Talmud.CeremonySequence
open Catalog

/- SOURCE: Berakhot 52b:24–25.
MODELING: In the school of Hillel’s sequence as reported by Meir and Judah, compare the positions of light and spices. Fixed endpoints and meal placements are as in each report. -/

def hillelOrder (p : Person) (light : Nat) (spices : Nat) :=
 (p=«rabbi-meir» ∧ (light=1 ∧ spices=2)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (light=3 ∧ spices=2))

theorem contrast (light : Nat) (spices : Nat) : hillelOrder «rabbi-meir» light spices ∨ hillelOrder «rabbi-yehudah-b-ilai» light spices → spices=2 := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold hillelOrder; grind

theorem intersection (light : Nat) (spices : Nat) : hillelOrder «rabbi-meir» light spices ∨ hillelOrder «rabbi-yehudah-b-ilai» light spices → (spices<light ↔ hillelOrder «rabbi-yehudah-b-ilai» light spices) := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold hillelOrder; grind

end Talmud.CeremonySequence
