import VerifiedTalmud.Catalog

namespace Talmud.HearingPositions
open Catalog
set_option autoImplicit false

def valid (p : Person) (a r : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ r) ∨ (p=«rabbi-yose-b-chalafta» ∧ r ∧ a)

theorem separate (a r : Prop) : (valid «rabbi-yehudah-b-ilai» a r ∧ ¬valid «rabbi-yose-b-chalafta» a r) ↔ r ∧ ¬a := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold valid at *
  grind

theorem inference (a r : Prop) (h : valid «rabbi-yose-b-chalafta» a r) : valid «rabbi-yehudah-b-ilai» a r ∧ ¬valid «rabbi-yose-b-chalafta» (¬a) r := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold valid at *
  grind

end Talmud.HearingPositions
