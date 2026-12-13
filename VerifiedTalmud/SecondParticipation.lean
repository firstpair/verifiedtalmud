import VerifiedTalmud.Catalog

namespace Talmud.SecondParticipation
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:1:7.
MODELING: Assess access for a woman on the two occasions under Meir and Yose. Eligible captures all other requirements. Use the opening statements, avoiding the reversed patronymic later. -/

def conditional (p : Person) (second : Prop) (companions : Prop) (eligible : Prop) := p=«rabbi-meir» ∧ eligible ∧ (¬second ∨ companions)

def independent (p : Person) (eligible : Prop) := p=«rabbi-yose-b-chalafta» ∧ eligible

theorem soleDivergence (second : Prop) (companions : Prop) (eligible : Prop) : independent «rabbi-yose-b-chalafta» eligible ∧ ¬conditional «rabbi-meir» second companions eligible ↔ eligible ∧ second ∧ ¬companions := by
  unfold conditional independent at *
  grind

theorem supportNeeded (second : Prop) (eligible : Prop) : ¬conditional «rabbi-meir» second False eligible ∧ conditional «rabbi-meir» second True eligible ↔ eligible ∧ second := by
  unfold conditional at *
  grind

end Talmud.SecondParticipation
