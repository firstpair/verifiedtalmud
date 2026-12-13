import VerifiedTalmud.Catalog

namespace Talmud.EtrogVersions
open Catalog
set_option autoImplicit false

def fit (authority : Person) (firstVersion firstDay mice : Prop) :=
  authority = «rav» ∧ ¬firstDay ∧ ¬(firstVersion ∧ mice)

theorem distinguish (f m : Prop) :
    fit «rav» False f m ∧ ¬fit «rav» True f m ↔ ¬f ∧ m := by
  unfold fit
  grind

theorem robust (f m : Prop) :
    (∀ version : Prop, fit «rav» version f m) ↔ ¬f ∧ ¬m := by
  constructor
  · intro h
    have a := h True
    unfold fit at a
    grind
  · unfold fit
    grind

end Talmud.EtrogVersions
