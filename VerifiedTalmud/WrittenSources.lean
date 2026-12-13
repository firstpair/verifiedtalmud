import VerifiedTalmud.Catalog

namespace Talmud.WrittenSources
open Catalog
set_option autoImplicit false

def count (p : Person) (w o : Nat) := p=«rabbi-elazar-b-pedat» ∧ (o<w)

theorem dominance (w o : Nat) (h : count «rabbi-elazar-b-pedat» w o) : 2*w>w+o ∧ w-o≥1 := by
  unfold count at *
  grind

theorem parity (w o : Nat) (h : count «rabbi-elazar-b-pedat» w o) (n : Nat) : count «rabbi-elazar-b-pedat» (w+n) (o+n) ∧ ¬count «rabbi-elazar-b-pedat» w (o+(w-o)) := by
  unfold count at *
  grind

end Talmud.WrittenSources
