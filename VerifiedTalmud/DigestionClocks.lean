import VerifiedTalmud.Catalog

namespace Talmud.DigestionClocks
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 8:7:1–3.
MODELING: Use half-open windows from the end of the meal to digestion or renewed hunger. Times are arbitrary nonnegative ticks without assumed physiological order. -/

def timely (p : Person) time digestion (hunger : Nat) :=
 (p=«shmuel-(amora)» ∧ (time<digestion)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (time<hunger))

theorem contrast time digestion (hunger : Nat) : timely «shmuel-(amora)» time digestion hunger ∧ ¬timely «rabbi-yochanan-b-napacha» time digestion hunger ↔ hunger≤time ∧ time<digestion := by
  have ne : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold timely; grind

theorem intersection time digestion (hunger : Nat) : timely «rabbi-yochanan-b-napacha» time digestion hunger ∧ ¬timely «shmuel-(amora)» time digestion hunger ↔ digestion≤time ∧ time<hunger := by
  have ne : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold timely; grind

end Talmud.DigestionClocks
