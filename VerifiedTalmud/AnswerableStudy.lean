import VerifiedTalmud.Catalog

namespace Talmud.AnswerableStudy
open Catalog
set_option autoImplicit false

def response (p : Person) (k a d : Prop) := p=«rabbi-chiyya» ∧ ((a ↔ k) ∧ (¬k → d))

theorem seek (k a d : Prop) (h : response «rabbi-chiyya» k a d) (x : ¬d) : k ∧ a := by
  unfold response at *
  grind

theorem choice (k a d : Prop) (h : response «rabbi-chiyya» k a d) : (a ∨ d) ∧ (¬a → ¬k) := by
  unfold response at *
  grind

end Talmud.AnswerableStudy
