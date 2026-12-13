import VerifiedTalmud.Catalog

namespace Talmud.RepudiationConditions
open Catalog
set_option autoImplicit false

def permitted (s b h d c : Prop) := (¬s ∨ b ∧ h ∧ d ∧ c)

theorem gap (b h d c : Prop) : (permitted False b h d c ∧ ¬ permitted True b h d c) ↔ ¬b ∨ ¬h ∨ ¬d ∨ ¬c := by
  unfold permitted at *
  grind

theorem court (b h d : Prop) : (permitted True b h d True ∧ ¬ permitted True b h d False) ↔ b ∧ h ∧ d := by
  unfold permitted at *
  grind

end Talmud.RepudiationConditions
