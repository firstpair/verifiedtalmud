import VerifiedTalmud.Catalog

namespace Talmud.TentTransfer
open Catalog
set_option autoImplicit false

def authority (p : Person) (a b : Prop) := (p=«moses» ∧ a ∧ ¬b) ∨ (p=«joshua» ∧ ¬a ∧ b)

theorem exchange (a b c d : Prop) (h : authority «moses» a b) (k : authority «joshua» c d) : (a ↔ d) ∧ (b ↔ c) ∧ ¬(b ∧ d) := by
  have distinct : «moses» ≠ «joshua» := by decide
  unfold authority at *
  grind

theorem selector (a b : Prop) (h : authority «moses» a b ∨ authority «joshua» a b) : (a ↔ ¬b) ∧ (b ↔ authority «joshua» a b) := by
  have distinct : «moses» ≠ «joshua» := by decide
  unfold authority at *
  grind

end Talmud.TentTransfer
