import VerifiedTalmud.Catalog

namespace Talmud.AbsenceAssurance
open Catalog
set_option autoImplicit false

def requirement (p : Person) (m b : Prop) := p=«rav» ∧ (m → b)

theorem direction (m b : Prop) (h : requirement «rav» m b) (k : ¬b) : ¬m ∧ ¬requirement «rav» True b := by
  unfold requirement at *
  grind

theorem asymmetry (m b : Prop) : (requirement «rav» m b ∧ ¬requirement «rav» b m) ↔ b ∧ ¬m := by
  unfold requirement at *
  grind

end Talmud.AbsenceAssurance
