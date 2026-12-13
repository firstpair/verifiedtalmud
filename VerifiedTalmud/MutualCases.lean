import VerifiedTalmud.Catalog

namespace Talmud.MutualCases
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a b c d : Prop) := p=«abaye» ∧ ((a → b) ∧ (c → d))

theorem paired (a b c d : Prop) (x : transfer «abaye» a b c d) (y : a ∧ c) : b ∧ d := by
  unfold transfer at *
  grind

theorem exclusive (a b c d : Prop) (x : transfer «abaye» a b c d) (y : ¬b ∨ ¬d) : ¬a ∨ ¬c := by
  unfold transfer at *
  grind

end Talmud.MutualCases
