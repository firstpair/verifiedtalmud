import VerifiedTalmud.Catalog

namespace Talmud.MeirQuestions
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:1:6.
MODELING: Meir requires identifying the subject, reasons and number of grounds. Treat completeness as necessary only. -/

def allThree (p : Person) (who : Prop) (why : Prop) (number : Prop) (heed : Prop) := p=«rabbi-meir» ∧ (heed → who ∧ why ∧ number)

def two (who : Prop) (why : Prop) (heed : Prop) := heed → who ∧ why

theorem enumeratingGrounds (who : Prop) (why : Prop) (number : Prop) (heed : Prop) : two who why heed ∧ ¬allThree «rabbi-meir» who why number heed ↔ heed ∧ who ∧ why ∧ ¬number := by
  unfold allThree two at *
  grind

theorem underdetermination (who : Prop) (why : Prop) (number : Prop) : who → why → number → allThree «rabbi-meir» who why number True ∧ allThree «rabbi-meir» who why number False := by
  unfold allThree at *
  grind

end Talmud.MeirQuestions
