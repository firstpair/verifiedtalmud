import VerifiedTalmud.Catalog

namespace Talmud.TerumaPairs
open Catalog

/- SOURCE: Pesachim 14a:4–5.
MODELING: Yosei’s report on burning teruma with an impure portion. The other is either pure or doubtful. Compare requirements of separate burning and hold Passover conditions fixed. -/

def separate (p : Person) (doubt : Prop) :=
 (p=Person.eliezer ∧ (True)) ∨ (p=«rabbi-yehoshua-b-hananyah» ∧ (¬doubt))

theorem contrast (doubt : Prop) : separate Person.eliezer doubt ∧ ¬separate «rabbi-yehoshua-b-hananyah» doubt ↔ doubt := by
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold separate; grind

theorem intersection (doubt : Prop) : separate Person.eliezer doubt ∧ separate «rabbi-yehoshua-b-hananyah» doubt ↔ ¬doubt := by
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold separate; grind

end Talmud.TerumaPairs
