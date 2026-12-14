import VerifiedTalmud.Catalog

namespace Talmud.AnswerAvailable
open Catalog

/- SOURCE: Chullin 84b:9.
MODELING: Model Abba’s report of Hiyya’s inability and Elazar HaKappar’s reply. Availability to either teacher is enough to refute an inference of universal absence. -/

def report (a b : Person) (x y : Prop) := a=«rabbi-chiyya» ∧ b=«rabbi-elazar-hakappar» ∧ ¬x ∧ y

def unanswered (firstAnswer : Prop) (otherAnswer : Prop) := ¬firstAnswer ∧ ¬otherAnswer

theorem failedGeneralization (firstAnswer : Prop) (otherAnswer : Prop) : report «rabbi-chiyya» «rabbi-elazar-hakappar» firstAnswer otherAnswer → ¬(¬firstAnswer → unanswered firstAnswer otherAnswer) := by
  unfold report unanswered at *
  grind

theorem nontransfer (firstAnswer : Prop) (otherAnswer : Prop) : report «rabbi-chiyya» «rabbi-elazar-hakappar» firstAnswer otherAnswer → ¬(otherAnswer → firstAnswer) := by
  unfold report at *
  grind

end Talmud.AnswerAvailable
