import VerifiedTalmud.Catalog

namespace Talmud.CarryDomains
open Catalog
set_option autoImplicit false

def combine (p : Person) (l d : Prop) := p=«rabbi-yose-b-chalafta» ∧ (l ∧ d)

theorem separation (l d : Prop) : (l ∧ ¬combine «rabbi-yose-b-chalafta» l d) ↔ l ∧ ¬d := by
  unfold combine at *
  grind

theorem irrelevance (l : Prop) : (combine «rabbi-yose-b-chalafta» l True ↔ combine «rabbi-yose-b-chalafta» l False) ↔ ¬l := by
  unfold combine at *
  grind

end Talmud.CarryDomains
