import VerifiedTalmud.Catalog

namespace Talmud.WarningSequence
open Catalog
set_option autoImplicit false

def chronology (p : Person) (w d j : Nat) := p=«rabbi-elazar-b-shimon» ∧ (w<d ∧ d<j)

theorem order (w d j : Nat) (x : chronology «rabbi-elazar-b-shimon» w d j) : w+2≤j ∧ ¬chronology «rabbi-elazar-b-shimon» j d w := by
  unfold chronology at *
  grind

theorem boundary (w j : Nat) : (∃ d, chronology «rabbi-elazar-b-shimon» w d j) ↔ w+1<j := by
  unfold chronology at *
  grind

end Talmud.WarningSequence
