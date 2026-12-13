import VerifiedTalmud.Catalog

namespace Talmud.GraftDirection
open Catalog
set_option autoImplicit false

def allowed (p : Person) (scionTree stockTree : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ ¬scionTree ∧ stockTree

theorem asymmetry (a b c : Prop) (h : allowed «rabbi-yehudah-b-ilai» a b) : ¬allowed «rabbi-yehudah-b-ilai» b c ∧ ¬allowed «rabbi-yehudah-b-ilai» c a := by
  unfold allowed at *
  grind

theorem oneWay (a b : Prop) : (allowed «rabbi-yehudah-b-ilai» a b ∨ allowed «rabbi-yehudah-b-ilai» b a) ↔ ¬(a ↔ b) := by
  unfold allowed at *
  grind

end Talmud.GraftDirection
