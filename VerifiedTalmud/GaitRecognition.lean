import VerifiedTalmud.Catalog

namespace Talmud.GaitRecognition
open Catalog
set_option autoImplicit false

def evident (p : Person) (r w : Prop) := p=«rav-pappa» ∧ (¬r ∧ w)

theorem reconcile (r w : Prop) (x : evident «rav-pappa» r w) : ¬(¬r → ¬w) ∧ ¬(r ↔ w) := by
  unfold evident at *
  grind

theorem reading (r w : Prop) (x : evident «rav-pappa» r w) (b : Prop) (h : b ↔ r ∨ w) : b ∧ ¬(b → r) := by
  unfold evident at *
  grind

end Talmud.GaitRecognition
