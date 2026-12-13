import VerifiedTalmud.Catalog

namespace Talmud.OpposingPairTiming
open Catalog
set_option autoImplicit false

def leave (p : Person) (e b : Prop) := p=«rav» ∧ (e ∧ b)

theorem dispute (b : Prop) : (leave «rav» True b ∧ ¬leave «rav» False b) ↔ b := by
  unfold leave at *
  grind

theorem timing (e : Prop) : (¬(leave «rav» e True ↔ leave «rav» e False)) ↔ e := by
  unfold leave at *
  grind

end Talmud.OpposingPairTiming
