import VerifiedTalmud.Catalog

namespace Talmud.TempleExceptions
open Catalog
set_option autoImplicit false

def permitted (p : Person) (temple hinge lower replacement : Prop) :=
  p = «rebbi-yose-b-rebbu-abun» ∧ temple ∧ ((hinge ∧ lower) ∨ (¬hinge ∧ replacement))

theorem common (t l r : Prop) :
    (∀ h : Prop, permitted «rebbi-yose-b-rebbu-abun» t h l r) ↔ t ∧ l ∧ r := by
  constructor
  · intro h
    have a := h True
    have b := h False
    unfold permitted at *
    grind
  · intro a h
    unfold permitted
    grind

theorem neither (l r : Prop) :
    ¬permitted «rebbi-yose-b-rebbu-abun» True True l r ∧
    ¬permitted «rebbi-yose-b-rebbu-abun» True False l r ↔ ¬l ∧ ¬r := by
  unfold permitted at *
  grind

end Talmud.TempleExceptions
