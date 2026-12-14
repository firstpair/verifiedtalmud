import VerifiedTalmud.Catalog

namespace Talmud.SeedException
open Catalog
set_option autoImplicit false

def requirements (s l c : Prop) := ((l ↔ ¬s) ∧ (c ↔ ¬s))

theorem parallel (s l c : Prop) (x : requirements s l c) : (l ↔ c) ∧ ¬(l ∧ ¬c) := by
  unfold requirements at *
  grind

theorem recover (s l c : Prop) (x : requirements s l c) (h : ¬l ∨ ¬c) : s ∧ ¬l ∧ ¬c := by
  unfold requirements at *
  grind

end Talmud.SeedException
