import VerifiedTalmud.Catalog

namespace Talmud.MorningLamb
open Catalog
set_option autoImplicit false

def contrast (p : Person) (m a : Prop) := p=«rav-ulla-b-rav-ilai» ∧ (m ∧ ¬(m ∧ a))

theorem exclude (m a : Prop) (x : contrast «rav-ulla-b-rav-ilai» m a) : ¬a ∧ ¬(m → a) := by
  unfold contrast at *
  grind

theorem alternative : ¬contrast «rav-ulla-b-rav-ilai» True True ∧ contrast «rav-ulla-b-rav-ilai» True False := by
  unfold contrast at *
  grind

end Talmud.MorningLamb
