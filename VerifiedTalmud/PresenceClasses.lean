import VerifiedTalmud.Catalog

namespace Talmud.PresenceClasses
open Catalog

/- SOURCE: Sotah 42a:2–3.
MODELING: Elazar gives two one-way implications. Treat them as claims about a single congregation without inferring the converse or making historical predictions. -/

def claims (p : Person) (flattery revulsion exile : Prop) :=
 p=«rabbi-elazar-b-pedat» ∧ (flattery → revulsion) ∧ (flattery → exile)

theorem exclude (f r e : Prop) (h : claims «rabbi-elazar-b-pedat» f r e) (k : ¬r ∨ ¬e) : ¬f := by
  unfold claims at *
  grind

theorem openCause : claims «rabbi-elazar-b-pedat» True True True ∧ claims «rabbi-elazar-b-pedat» False True True := by
  unfold claims at *
  grind

end Talmud.PresenceClasses
