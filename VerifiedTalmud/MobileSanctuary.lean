import VerifiedTalmud.Catalog

namespace Talmud.MobileSanctuary
open Catalog
set_option autoImplicit false

def analogy (p : Person) (d t b : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ ((d → b) ∧ (t → ¬b))

theorem conflict (d t b : Prop) (h : analogy «rebbi-yose-b-rebbu-abun» d t b) (x : d) : b ∧ ¬t := by
  unfold analogy at *
  grind

theorem possibility (d t : Prop) : (analogy «rebbi-yose-b-rebbu-abun» d t True ∨ analogy «rebbi-yose-b-rebbu-abun» d t False) ↔ ¬(d ∧ t) := by
  unfold analogy at *
  grind

end Talmud.MobileSanctuary
