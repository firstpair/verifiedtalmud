import VerifiedTalmud.Catalog

namespace Talmud.NeighboringDays
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 19:4:1.
MODELING: Consider only the two erroneous substitutions of days in the Mishnah. The scheduled day is either before or after the Sabbath. -/

def neighboringDays (p : Person) (before : Prop) (after : Prop) :=
 (p=Person.eliezer ∧ (before ∨ after)) ∨ (p=«rabbi-yehoshua-b-hananyah» ∧ (before))

theorem contrast (before : Prop) (after : Prop) : neighboringDays Person.eliezer before after ∧ ¬neighboringDays «rabbi-yehoshua-b-hananyah» before after ↔ after ∧ ¬before := by
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold neighboringDays; grind

theorem intersection (before : Prop) (after : Prop) : neighboringDays Person.eliezer before after ∧ neighboringDays «rabbi-yehoshua-b-hananyah» before after ↔ before := by
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold neighboringDays; grind

end Talmud.NeighboringDays
