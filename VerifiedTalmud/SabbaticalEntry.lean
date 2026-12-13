import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 4:6:3. Yoḥanan and Reish Lakish on general benefit vows in the Sabbatical year.
MODEL: For Reish Lakish, contrast a food-only vow. The timing variable denotes a vow made during rather than before that year.
-/
namespace Talmud.SabbaticalEntry
open Catalog

def enter (v : Person) (food : Prop) :=
  v=«rabbi-yochanan-b-napacha» ∨ food
def eat (v : Person) (during : Prop) :=
  v=«rabbi-yochanan-b-napacha» ∨ during

theorem separateActs (f d : Prop) :
    enter «rabbi-shimon-b-lakish» f ∧ ¬eat «rabbi-shimon-b-lakish» d ↔ f ∧ ¬d := by
  simp [enter,eat,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]

theorem contrast (d : Prop) :
    (eat «rabbi-yochanan-b-napacha» d ↔ eat «rabbi-shimon-b-lakish» d) ∧ ¬(enter «rabbi-yochanan-b-napacha» False ↔ enter «rabbi-shimon-b-lakish» False) ↔ d := by
  simp [enter,eat,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]

end Talmud.SabbaticalEntry
