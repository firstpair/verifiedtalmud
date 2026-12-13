import VerifiedTalmud.Catalog

namespace Talmud.LeaningAfter
open Catalog
set_option autoImplicit false

def actions (p : Person) (i a b : Prop) := p=«yoav» ∧ (i ∧ ¬a ∧ b)

theorem distinguish (i a b : Prop) (x : actions «yoav» i a b) : ¬(i → a) ∧ ¬(b → a) := by
  unfold actions at *
  grind

theorem restraint (i a b d : Prop) (x : actions «yoav» i a b) (h : i → ¬d → a) : d ∧ ¬(¬a → ¬i) := by
  unfold actions at *
  grind

end Talmud.LeaningAfter
