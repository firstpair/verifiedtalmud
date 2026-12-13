import VerifiedTalmud.Catalog

namespace Talmud.CourtyardSeat
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:10:3–4.
MODELING: Compare Hiyya’s Davidic exception with Lakish’s exclusion. Test actual seating inside the courtyard only, excluding leaning and composure for prayer as alternative explanations. -/

def violates (p : Person) (inside : Prop) (royal : Prop) (seated : Prop) :=
 (p=«rabbi-chiyya» ∧ (inside ∧ seated ∧ ¬royal)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (inside ∧ seated))

theorem contrast (inside : Prop) (royal : Prop) (seated : Prop) : violates «rabbi-shimon-b-lakish» inside royal seated ∧ ¬violates «rabbi-chiyya» inside royal seated ↔ inside ∧ seated ∧ royal := by
  have ne : «rabbi-chiyya» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold violates; grind

theorem intersection (inside : Prop) (royal : Prop) (seated : Prop) : ¬seated → ¬violates «rabbi-chiyya» inside royal seated ∧ ¬violates «rabbi-shimon-b-lakish» inside royal seated := by
  have ne : «rabbi-chiyya» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold violates; grind

end Talmud.CourtyardSeat
