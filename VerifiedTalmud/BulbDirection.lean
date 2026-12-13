import VerifiedTalmud.Catalog

namespace Talmud.BulbDirection
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a b : Prop) := p=«rabbi-yohanan-b-nuri» ∧ (a ∧ ¬b)

theorem asymmetry (a b : Prop) (h : transfer «rabbi-yohanan-b-nuri» a b) : ¬(a ↔ b) ∧ ¬transfer «rabbi-yohanan-b-nuri» b a := by
  unfold transfer at *
  grind

theorem effect (a b : Prop) (h : transfer «rabbi-yohanan-b-nuri» a b) (l o : Prop) : ((l ∧ a) ∨ (o ∧ b)) ↔ l := by
  unfold transfer at *
  grind

end Talmud.BulbDirection
