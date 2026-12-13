import VerifiedTalmud.Catalog

namespace Talmud.IncenseObjection
open Catalog
set_option autoImplicit false

def incense (p : Person) (m t : Prop) := p=«rav-chisda» ∧ ((t ↔ ¬m))

theorem pressure (m t l : Prop) (x : incense «rav-chisda» m t) (y : t → l) : ¬l → m ∧ ¬t := by
  unfold incense at *
  grind

theorem counter (m l : Prop) : (incense «rav-chisda» m True ∧ ¬(True → l)) ↔ ¬m ∧ ¬l := by
  unfold incense at *
  grind

end Talmud.IncenseObjection
