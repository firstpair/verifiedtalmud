import VerifiedTalmud.Catalog

namespace Talmud.SaltedReport
open Catalog
set_option autoImplicit false

def argument (p : Person) (b a e : Prop) := p=«abaye» ∧ ((b → a) ∧ (a → e))

theorem challenge (b a e : Prop) (x : argument «abaye» b a e) (y : b) : e ∧ ¬(¬e ∧ b) := by
  unfold argument at *
  grind

theorem gap (b a : Prop) (x : b) : ¬ argument «abaye» b a False ∧ ((b → a) ↔ ¬(a → False)) := by
  unfold argument at *
  grind

end Talmud.SaltedReport
