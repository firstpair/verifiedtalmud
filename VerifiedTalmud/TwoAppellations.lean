import VerifiedTalmud.Catalog

namespace Talmud.TwoAppellations
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 10:4:2.
MODELING: Fix the version that locates the disagreement in two appellations. The parties agree on liability with one. These are Eliezer and Joshua of the cited dispute, distinct from the later report of Eleazar. -/

def strictCase (p : Person) (due : Prop) := p=Person.eliezer ∧ due

def qualified (p : Person) (distinct : Prop) (due : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (due ↔ ¬distinct)

theorem jointAttribution (distinct : Prop) (due : Prop) : strictCase Person.eliezer due ∧ qualified «rabbi-yehoshua-b-hananyah» distinct due ↔ due ∧ ¬distinct := by
  unfold strictCase qualified at *
  grind

theorem diagnosticExemption (distinct : Prop) (due : Prop) : ¬due → (strictCase Person.eliezer due ∨ qualified «rabbi-yehoshua-b-hananyah» distinct due ↔ distinct ∧ ¬strictCase Person.eliezer due) := by
  unfold strictCase qualified at *
  grind

end Talmud.TwoAppellations
