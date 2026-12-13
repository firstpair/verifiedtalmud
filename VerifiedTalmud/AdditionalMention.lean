import VerifiedTalmud.Catalog

namespace Talmud.AdditionalMention
open Catalog
set_option autoImplicit false

def prayer (p : Person) (m r g : Prop) := p=«rabbi-oshaya» ∧ ((m ↔ r) ∧ (m ↔ g))

theorem parallel (m r g : Prop) (x : prayer «rabbi-oshaya» m r g) : (r ↔ g) ∧ (g → m) := by
  unfold prayer at *
  grind

theorem independent (r g : Prop) : (¬prayer «rabbi-oshaya» True r g ∧ ¬prayer «rabbi-oshaya» False r g) ↔ ¬(r ↔ g) := by
  unfold prayer at *
  grind

end Talmud.AdditionalMention
