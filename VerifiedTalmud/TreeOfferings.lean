import VerifiedTalmud.Catalog

namespace Talmud.TreeOfferings
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 1:2:2.
MODELING: Use the tree whose prior cultic status has been annulled. Only the comparison of permitted uses is modeled. Reish Lakish asks the question about a lulav, the discussion supplies the answer. -/

inductive Use where | fuel | palm | fruits
open Use
def eligible (judge : Person) (which : Use) :=
  which = palm ∨ (which = fruits ∧ judge = «rabbi-yehudah-b-ilai»)
def majority (which : Use) := which = palm

theorem exactDifference (u : Use) :
    (eligible «rabbi-yehudah-b-ilai» u ∧ ¬ majority u) ↔ u = fruits := by
  cases u <;> simp [eligible,majority]

def question (p : Person) (templeLike answer : Prop) :=
  p = «rabbi-shimon-b-lakish» ∧ (answer ↔ ¬ templeLike)

theorem palmAnswer (temple : Prop) :
    question «rabbi-shimon-b-lakish» temple (majority palm) ↔ ¬ temple := by
  simp [question,majority]

theorem sameInputs :
    eligible «rabbi-yehudah-b-ilai» palm ∧ majority palm ∧
    ¬ eligible «rabbi-yehudah-b-ilai» fuel ∧ ¬ majority fuel ∧
    ¬ (eligible «rabbi-yehudah-b-ilai» fruits ↔ majority fruits) := by
  simp [eligible,majority]

end Talmud.TreeOfferings
