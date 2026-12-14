import VerifiedTalmud.Catalog

namespace Talmud.FatMistakeReports
open Catalog
set_option autoImplicit false

def exempt (p : Person) (r m e : Prop) := p=«rava» ∧ ((e ↔ ¬m ∨ r))

theorem compare (m a b : Prop) (h : exempt «rava» True m a) (k : exempt «rava» False m b) : (a≠b ↔ m) ∧ (b → a) := by
  unfold exempt at *
  grind

theorem denial (r m e : Prop) (x : exempt «rava» r m e) : (¬e ↔ m ∧ ¬r) := by
  unfold exempt at *
  grind

end Talmud.FatMistakeReports
