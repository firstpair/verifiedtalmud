import VerifiedTalmud.Catalog

namespace Talmud.MatzaReading
open Catalog
set_option autoImplicit false

def optional (p : Person) (w f : Prop) := p=«shimon-bar-yochai» ∧ w ∧ f

theorem exception (w f : Prop) : w ∧ ¬optional «shimon-bar-yochai» w f ↔ w ∧ ¬f := by
  unfold optional at *
  grind

theorem separate (w f : Prop) (h : optional «shimon-bar-yochai» w f) : w ∧ ¬optional «shimon-bar-yochai» w False ∧ ¬optional «shimon-bar-yochai» False f := by
  unfold optional at *
  grind

end Talmud.MatzaReading
