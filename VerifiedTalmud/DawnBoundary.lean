import VerifiedTalmud.Catalog

namespace Talmud.DawnBoundary
open Catalog
set_option autoImplicit false

def boundary (p : Person) (n b a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((n → b ∧ ¬a) ∧ (¬n → a ∧ ¬b))

theorem opposite (n b a : Prop) (x : boundary «rabbi-yehudah-b-ilai» n b a) : (b ↔ ¬a) ∧ (b ↔ n) := by
  unfold boundary at *
  grind

theorem reverseOrder (n b a c d : Prop) (x : boundary «rabbi-yehudah-b-ilai» n b a) (y : boundary «rabbi-yehudah-b-ilai» (¬n) c d) : (b ↔ d) ∧ (a ↔ c) := by
  unfold boundary at *
  grind

end Talmud.DawnBoundary
