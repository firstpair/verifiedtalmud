import VerifiedTalmud.Catalog

namespace Talmud.SisterResponses
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:7:1.
MODELING: In the mixed-age sisters case assume no prior repudiation. Distinguish the initial responses of teaching repudiation, waiting, and a paired divorce and release. Record only whether to wait or proceed to formal separations. -/

def plan (p : Person) (waitNow formal : Prop) :=
  (waitNow ↔ p=«rabban-gamliel») ∧ (formal ↔ p=«rabbi-yehoshua-b-hananyah»)

theorem possible (w f : Prop) : (plan «rabban-gamliel» w f ∨ plan Person.eliezer w f ∨ plan «rabbi-yehoshua-b-hananyah» w f) ↔ ¬(w ∧ f) := by
  have a : «rabban-gamliel» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  have b : Person.eliezer ≠ «rabban-gamliel» := by decide
  have c : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold plan
  grind

theorem waiting (w : Prop) : (plan «rabban-gamliel» w False ∧ ¬plan Person.eliezer w False) ↔ w := by
  have a : «rabban-gamliel» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  have b : Person.eliezer ≠ «rabban-gamliel» := by decide
  unfold plan
  grind

end Talmud.SisterResponses
