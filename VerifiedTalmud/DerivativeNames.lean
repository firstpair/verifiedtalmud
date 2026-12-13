import VerifiedTalmud.Catalog

namespace Talmud.DerivativeNames
open Catalog
set_option autoImplicit false

def naming (p : Person) (f d : Prop) := p=«rabbi-yose-b-chalafta» ∧ f ∨ p=«rabbi-yehudah-b-betera-(i)» ∧ (f ∨ d)

theorem direction (f d : Prop) (h : naming «rabbi-yose-b-chalafta» f d) : naming «rabbi-yehudah-b-betera-(i)» f d ∧ naming «rabbi-yose-b-chalafta» f False := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-betera-(i)» := by decide
  unfold naming at *
  grind

theorem gap (f d : Prop) : naming «rabbi-yehudah-b-betera-(i)» f d ∧ ¬naming «rabbi-yose-b-chalafta» f d ↔ d ∧ ¬f := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-betera-(i)» := by decide
  unfold naming at *
  grind

end Talmud.DerivativeNames
