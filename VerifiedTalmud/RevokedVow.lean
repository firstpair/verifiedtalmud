import VerifiedTalmud.Catalog

namespace Talmud.RevokedVow
open Catalog
set_option autoImplicit false

def pair (p : Person) (survives otherGround sin elevation : Prop) :=
  p = «rabbi-yishmael-b-yohanan-b-berokah» ∧
  (sin ↔ survives ∨ otherGround) ∧ (elevation ↔ survives)

theorem asymmetric (s g : Prop) :
    pair «rabbi-yishmael-b-yohanan-b-berokah» s g True False ↔
      ¬s ∧ g := by
  unfold pair
  grind

theorem without_ground (s a b : Prop)
    (h : pair «rabbi-yishmael-b-yohanan-b-berokah» s False a b) :
    a ↔ b := by
  unfold pair at h
  grind

end Talmud.RevokedVow
