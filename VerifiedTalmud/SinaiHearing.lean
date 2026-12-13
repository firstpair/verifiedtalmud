import VerifiedTalmud.Catalog

namespace Talmud.SinaiHearing
open Catalog
set_option autoImplicit false

def hearing (p : Person) (s c a : Prop) := p=«moses» ∧ ((a ↔ s) ∨ (a ↔ c))

theorem separate (s c : Prop) : (hearing «moses» s c True ∧ hearing «moses» s c False) ↔ ¬(s ↔ c) := by
  unfold hearing at *
  grind

theorem invariant (s c a : Prop) (x : hearing «moses» s c a) (q : s ↔ c) : (a ↔ c) ∧ ¬hearing «moses» s c (¬a) := by
  unfold hearing at *
  grind

end Talmud.SinaiHearing
