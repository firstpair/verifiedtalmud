import VerifiedTalmud.Catalog

namespace Talmud.MendedTear
open Catalog
set_option autoImplicit false

def repair (v n : Prop) := (¬v ∧ n)

theorem overlap (v : Prop) : (repair v True ∧ ¬ repair v False) ↔ ¬v := by
  unfold repair at *
  grind

theorem evidence (v n : Prop) (x : ¬ repair v n) : (n → v) ∧ (¬v → ¬n) ∧ (¬ repair False n ↔ ¬n) := by
  unfold repair at *
  grind

end Talmud.MendedTear
