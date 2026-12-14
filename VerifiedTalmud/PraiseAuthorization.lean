import VerifiedTalmud.Catalog

namespace Talmud.PraiseAuthorization
open Catalog
set_option autoImplicit false

def test (p : Person) (m a u : Prop) := p=«moses» ∧ (u → m ∧ a)

theorem defect (m a u : Prop) (x : test «moses» m a u) (k : ¬m ∨ ¬a) : ¬u ∧ ¬(test «moses» m a True) := by
  unfold test at *
  grind

theorem separate (m a : Prop) : (test «moses» m a True ↔ m ∧ a) ∧ test «moses» m a False := by
  unfold test at *
  grind

end Talmud.PraiseAuthorization
