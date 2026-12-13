import VerifiedTalmud.Catalog

namespace Talmud.EngravedEphod
open Catalog
set_option autoImplicit false

def classification (p : Person) (e a n : Prop) := p=«rebbi-jacob-from-kefar-hanan» ∧ ((n ↔ e ∨ a))

theorem split (e a : Prop) (h : classification «rebbi-jacob-from-kefar-hanan» e a False) : ¬e ∧ ¬a ∧ classification «rebbi-jacob-from-kefar-hanan» True a True := by
  unfold classification at *
  grind

theorem discriminate (e : Prop) : (classification «rebbi-jacob-from-kefar-hanan» e True True ∧ classification «rebbi-jacob-from-kefar-hanan» e False False) ↔ ¬e := by
  unfold classification at *
  grind

end Talmud.EngravedEphod
