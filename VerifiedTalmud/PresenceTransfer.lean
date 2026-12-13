import VerifiedTalmud.Catalog

namespace Talmud.PresenceTransfer
open Catalog
set_option autoImplicit false

def transfer (p : Person) (d t b a : Prop) := p=«rav» ∧ ((d ∧ t ∧ b → a))

theorem missing (d t b a : Prop) (h : transfer «rav» d t b a) (x : d ∧ t) (y : ¬a) : ¬b := by
  unfold transfer at *
  grind

theorem absent (d t b : Prop) (h : ¬b) : transfer «rav» d t b False ∧ transfer «rav» d t b True := by
  unfold transfer at *
  grind

end Talmud.PresenceTransfer
