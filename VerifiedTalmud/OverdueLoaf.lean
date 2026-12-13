import VerifiedTalmud.Catalog

namespace Talmud.OverdueLoaf
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:7:2.
MODELING: Isolate the two defenses to the expired positive oath. An affirmative act defeats the omission defense. Loss of a defense does not by itself decide liability. -/

def defense (p : Person) warning (act : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (¬warning)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (¬act))

theorem contrast warning (act : Prop) : defense «rabbi-yochanan-b-napacha» warning act ∧ ¬defense «rabbi-shimon-b-lakish» warning act ↔ act ∧ ¬warning := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold defense; grind

theorem intersection warning (act : Prop) : (defense «rabbi-yochanan-b-napacha» warning act ↔ defense «rabbi-shimon-b-lakish» warning act) ↔ (warning ↔ act) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold defense; grind

end Talmud.OverdueLoaf
