import VerifiedTalmud.Catalog

namespace Talmud.ChildhoodMemory
open Catalog
set_option autoImplicit false

def origin (p : Person) (_home floor : Prop) :=
  p = «rabbi-chiyya» ∧ ¬floor

theorem contrast (h f : Prop) : origin «rabbi-chiyya» h f ∧ h ↔ h ∧ ¬f := by
  unfold origin at *
  grind

theorem independent (a b : Prop) :
    (origin «rabbi-chiyya» True a ↔ origin «rabbi-chiyya» False b) ↔ (a ↔ b) := by
  unfold origin at *
  grind

end Talmud.ChildhoodMemory
