import VerifiedTalmud.Catalog

namespace Talmud.JointPresentationChallenge
open Catalog
set_option autoImplicit false

def authentication (p : Person) (j w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (j ∨ w)

theorem gap (j w : Prop) : (authentication «rabbi-yehudah-b-ilai» j w ∧ ¬w ↔ j ∧ ¬w) ∧ (w → authentication «rabbi-yehudah-b-ilai» j w) := by
  unfold authentication at *
  grind

theorem comparison : authentication «rabbi-yehudah-b-ilai» True False ∧ ¬authentication «rabbi-yehudah-b-ilai» False False := by
  unfold authentication at *
  grind

end Talmud.JointPresentationChallenge
