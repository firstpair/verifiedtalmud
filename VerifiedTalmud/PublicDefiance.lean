import VerifiedTalmud.Catalog

namespace Talmud.PublicDefiance
open Catalog
set_option autoImplicit false

def expanded (p : Person) (d t v : Prop) := p=«rebbi-hanina-eyntanaya» ∧ (d ∨ t ∧ v)

theorem novel (d t v : Prop) : (expanded «rebbi-hanina-eyntanaya» d t v ∧ ¬d) ↔ ¬d ∧ t ∧ v := by
  unfold expanded at *
  grind

theorem publicity (d t : Prop) : (expanded «rebbi-hanina-eyntanaya» d t True ↔ expanded «rebbi-hanina-eyntanaya» d t False) ↔ (t → d) := by
  unfold expanded at *
  grind

end Talmud.PublicDefiance
