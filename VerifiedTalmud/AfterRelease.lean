import VerifiedTalmud.Catalog

namespace Talmud.AfterRelease
open Catalog
set_option autoImplicit false

def accounts (p : Person) (a e : Prop) := p=«rav» ∧ (a ↔ ¬e)

theorem separate (a e : Prop) (x : accounts «rav» a e) : accounts «rav» (¬a) (¬e) ∧ ¬accounts «rav» (¬a) e := by
  unfold accounts at *
  grind

theorem impossible (a : Prop) : ¬∃ e, accounts «rav» a e ∧ accounts «rav» (¬a) e := by
  unfold accounts at *
  grind

end Talmud.AfterRelease
