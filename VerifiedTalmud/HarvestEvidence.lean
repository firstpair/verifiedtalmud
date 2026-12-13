import VerifiedTalmud.Catalog

namespace Talmud.HarvestEvidence
open Catalog
set_option autoImplicit false

def witness (p : Person) (h s v : Prop) := p=«rav» ∧ ((h ∧ ¬s → ¬v))

theorem necessary (h s v : Prop) (x : witness «rav» h s v) (q : v) : (h → s) ∧ (¬s → ¬h) := by
  unfold witness at *
  grind

theorem additional (h v : Prop) : (witness «rav» h True v ∧ ¬witness «rav» h False v) ↔ h ∧ v := by
  unfold witness at *
  grind

end Talmud.HarvestEvidence
