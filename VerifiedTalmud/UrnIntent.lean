import VerifiedTalmud.Catalog

namespace Talmud.UrnIntent
open Catalog
set_option autoImplicit false

def rules (m a : Prop) := (m ∧ ¬a)

theorem uniform (m a : Prop) (h : rules m a) : ¬(m → a) ∧ ¬(m ↔ a) := by
  unfold rules at *
  grind

theorem test (m a : Prop) (x : rules m a) (v : Prop) : ¬(v ↔ m) ↔ (v ↔ a) := by
  unfold rules at *
  grind

end Talmud.UrnIntent
