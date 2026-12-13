import VerifiedTalmud.Catalog

namespace Talmud.SilentDefense
open Catalog
set_option autoImplicit false

def escape (p : Person) (i m r : Prop) := p=«rav-chisda» ∧ ((i → ¬m) ∧ r)

theorem alternative (i m r : Prop) (x : escape «rav-chisda» i m r) (a : i) : ¬m ∧ (m ∨ r) := by
  unfold escape at *
  grind

theorem necessity (i m r : Prop) (x : escape «rav-chisda» i m r) : ¬(¬m ∧ ¬r) ∧ (¬m → ¬(r → m)) := by
  unfold escape at *
  grind

end Talmud.SilentDefense
