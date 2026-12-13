import VerifiedTalmud.Catalog

namespace Talmud.SecondAtonement
open Catalog
set_option autoImplicit false

def purpose (p : Person) (a f : Prop) := p=«rav-ashi» ∧ f → ¬a

theorem infer (a f : Prop) (h : purpose «rav-ashi» a f) (x : f) : ¬a ∧ ¬purpose «rav-ashi» True f := by
  unfold purpose at *
  grind

theorem escape (a : Prop) : purpose «rav-ashi» a False ∧ ¬purpose «rav-ashi» a True ↔ a := by
  unfold purpose at *
  grind

end Talmud.SecondAtonement
