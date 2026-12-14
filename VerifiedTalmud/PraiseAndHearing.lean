import VerifiedTalmud.Catalog

namespace Talmud.PraiseAndHearing
open Catalog
set_option autoImplicit false

def reply (p : Person) (h k r : Prop) := p=«rav-dimi-brother-of-rav-safra» ∧ ((h → k) ∧ (r → h))

theorem distinguish (h k r : Prop) (x : reply «rav-dimi-brother-of-rav-safra» h k r) (y : ¬k) : ¬h ∧ ¬r := by
  unfold reply at *
  grind

theorem scope (k : Prop) : (reply «rav-dimi-brother-of-rav-safra» False k False ∧ ¬reply «rav-dimi-brother-of-rav-safra» False k True) := by
  unfold reply at *
  grind

end Talmud.PraiseAndHearing
