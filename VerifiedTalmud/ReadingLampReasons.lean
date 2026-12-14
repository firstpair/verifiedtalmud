import VerifiedTalmud.Catalog

namespace Talmud.ReadingLampReasons
open Catalog
set_option autoImplicit false

def answers (b t : Prop) := (b ∨ t)

theorem distinction (b t : Prop) : (answers b t ∧ ¬answers b False) ↔ ¬b ∧ t := by
  unfold answers at *
  grind

theorem robust (b t : Prop) : (answers False t ∧ answers b False) ↔ b ∧ t := by
  unfold answers at *
  grind

end Talmud.ReadingLampReasons
