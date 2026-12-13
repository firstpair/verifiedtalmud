import VerifiedTalmud.Catalog

namespace Talmud.KinshipExtension
open Catalog
set_option autoImplicit false

def extension (p : Person) (l d : Prop) := l ∧ (p=«mar-b-rav-ashi» ∨ p=«rava» ∧ ¬d)

theorem separate (l d : Prop) : (extension «mar-b-rav-ashi» l d ∧ ¬extension «rava» l d) ↔ l ∧ d := by
  have distinct : «mar-b-rav-ashi» ≠ «rava» := by decide
  unfold extension at *
  grind

theorem inadequate (l : Prop) (x : extension «rava» l False) : extension «mar-b-rav-ashi» l True ∧ ¬extension «rava» l True := by
  have distinct : «mar-b-rav-ashi» ≠ «rava» := by decide
  unfold extension at *
  grind

end Talmud.KinshipExtension
