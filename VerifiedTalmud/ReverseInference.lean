import VerifiedTalmud.Catalog

namespace Talmud.ReverseInference
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a w : Prop) := p=«rava» ∧ (a → w)

theorem contrary (a w : Prop) (x : transfer «rava» a w) (h : ¬w) : ¬a ∧ ¬transfer «rava» True w := by
  unfold transfer at *
  grind

theorem asymmetry (a w : Prop) : (transfer «rava» a w ∧ transfer «rava» w a) ↔ (a ↔ w) := by
  unfold transfer at *
  grind

end Talmud.ReverseInference
