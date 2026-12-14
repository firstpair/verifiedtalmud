import VerifiedTalmud.Catalog

namespace Talmud.SingleWifeInclusion
open Catalog
set_option autoImplicit false

def choice (w m c : Prop) := ((w ∨ m) ∧ ¬(w ∧ m) ∧ (c → ¬m))

theorem select (w m c : Prop) (h : choice w m c) (k : c) : w ∧ ¬m := by
  unfold choice at *
  grind

theorem openChoice (w m : Prop) : choice w m False ↔ (w ↔ ¬m) := by
  unfold choice at *
  grind

end Talmud.SingleWifeInclusion
