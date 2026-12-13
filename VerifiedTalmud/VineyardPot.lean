import VerifiedTalmud.Catalog

namespace Talmud.VineyardPot
open Catalog
set_option autoImplicit false

def vineyard (p : Person) (hole : Prop) :=
  hole ∧ p ≠ «shimon-bar-yochai»

theorem indistinguishable (a b : Prop) :
    (vineyard «shimon-bar-yochai» a ↔ vineyard «shimon-bar-yochai» b) ∧
    ((¬a ↔ ¬b) ↔ (a ↔ b)) := by
  unfold vineyard
  grind

theorem only_difference (p : Person) :
    (∀ h k : Prop, vineyard p h ↔ vineyard p k) ↔ p = «shimon-bar-yochai» := by
  constructor
  · intro h
    have q := h True False
    simp [vineyard] at q
    exact q
  · intro h
    simp [vineyard,h]

end Talmud.VineyardPot
