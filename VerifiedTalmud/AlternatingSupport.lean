import VerifiedTalmud.Catalog

namespace Talmud.AlternatingSupport
open Catalog
set_option autoImplicit false

def cases (a s c : Prop) := ((a → s) ∧ (s → c))

theorem turning (a s c : Prop) (h : cases a s c) (k : a) : c ∧ s := by
  unfold cases at *
  grind

theorem reject (a s c : Prop) (h : cases a s c) (k : ¬c) : ¬a ∧ ¬s := by
  unfold cases at *
  grind

end Talmud.AlternatingSupport
