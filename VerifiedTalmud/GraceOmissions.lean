import VerifiedTalmud.Catalog

namespace Talmud.GraceOmissions
open Catalog
set_option autoImplicit false

def formula (p : Person) (l d f : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (f → l ∧ d)

theorem incomplete (l d : Prop) (x : ¬(l ↔ d)) : formula «rabbi-eliezer-b-hyrcanus» l d False ∧ ¬formula «rabbi-eliezer-b-hyrcanus» l d True := by
  unfold formula at *
  grind

theorem otherRequirements (l d : Prop) : (formula «rabbi-eliezer-b-hyrcanus» l d True ∧ formula «rabbi-eliezer-b-hyrcanus» l d False) ↔ l ∧ d := by
  unfold formula at *
  grind

end Talmud.GraceOmissions
