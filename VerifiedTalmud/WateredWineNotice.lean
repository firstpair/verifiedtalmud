import VerifiedTalmud.Catalog

namespace Talmud.WateredWineNotice
open Catalog
set_option autoImplicit false

def clears (m d : Prop) := (¬m ∧ d)

theorem difference (m : Prop) : (clears m True ∧ ¬clears m False) ↔ ¬m := by
  unfold clears at *
  grind

theorem repair (m d : Prop) (x : ¬clears m d) : (clears False d ↔ d ∧ m) ∧ (clears m True ↔ ¬m ∧ ¬d) := by
  unfold clears at *
  grind

end Talmud.WateredWineNotice
