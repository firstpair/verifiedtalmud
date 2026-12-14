import VerifiedTalmud.Catalog

namespace Talmud.MixtureInference
open Catalog
set_option autoImplicit false

def challenge (p : Person) (w l d : Prop) := p=«rav-pappa» ∧ ((l → w) ∧ (d → l))

theorem containment (w l d : Prop) (x : challenge «rav-pappa» w l d) (y : ¬w) : ¬l ∧ ¬d := by
  unfold challenge at *
  grind

theorem dependency : challenge «rav-pappa» False False False ∧ ¬challenge «rav-pappa» False False True ∧ challenge «rav-pappa» True True False := by
  unfold challenge at *
  grind

end Talmud.MixtureInference
