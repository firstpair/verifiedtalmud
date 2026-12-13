import VerifiedTalmud.Catalog

namespace Talmud.ObservationLimits
open Catalog
set_option autoImplicit false

def appearance (p : Person) (w r o : Prop) := p=«rav-pappa» ∧ (o ↔ w ∧ r)

theorem retreat (w r : Prop) : (appearance «rav-pappa» w r False ∧ w) ↔ w ∧ ¬r := by
  unfold appearance at *
  grind

theorem diagnosis (r : Prop) : (appearance «rav-pappa» True r False ∧ appearance «rav-pappa» False r False) ↔ ¬r := by
  unfold appearance at *
  grind

end Talmud.ObservationLimits
