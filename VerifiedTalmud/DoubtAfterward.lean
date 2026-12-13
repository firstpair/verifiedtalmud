import VerifiedTalmud.Catalog

namespace Talmud.DoubtAfterward
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 9:4:1–4.
MODELING: In the second classification retain Eleazar’s literal accidental case. Distinguish an established status from a pre-status inquiry, with doubt and accident as separate grounds. -/

def covered (p : Person) (established accident doubt : Prop) := p=«rabbi-elazar-b-pedat» ∧ established ∧ (accident ∨ doubt)

theorem gap (e d : Prop) : covered «rabbi-elazar-b-pedat» e True d ∧ ¬covered «rabbi-elazar-b-pedat» e False d ↔ e ∧ ¬d := by
  unfold covered at *
  grind

theorem swap (e a d : Prop) : covered «rabbi-elazar-b-pedat» e a d ↔ covered «rabbi-elazar-b-pedat» e d a := by
  unfold covered at *
  grind

end Talmud.DoubtAfterward
