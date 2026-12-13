import VerifiedTalmud.Catalog

namespace Talmud.FinalEffect
open Catalog
set_option autoImplicit false

def testify (a w : Prop) := (¬a ∨ ¬w)

theorem dispute (w : Prop) : (testify False w ∧ ¬testify True w) ↔ w := by
  unfold testify at *
  grind

theorem change (a : Prop) : (testify a False ↔ testify a True) ↔ ¬a := by
  unfold testify at *
  grind

end Talmud.FinalEffect
