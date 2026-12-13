import VerifiedTalmud.Catalog

namespace Talmud.CompletionDays
open Catalog
set_option autoImplicit false

def extra (p : Person) (v : Prop) (d e : Nat) := p=«rabbi-elazar-b-pedat» ∧ (v ∧ e=30 ∨ ¬v ∧ e=30-d)

theorem difference (d e : Nat) (a : 0<d) (x : extra «rabbi-elazar-b-pedat» True d e) : ¬ extra «rabbi-elazar-b-pedat» False d e ∧ e>30-d := by
  unfold extra at *
  grind

theorem fifteen (e : Nat) (x : extra «rabbi-elazar-b-pedat» False 15 e) : 15+e=30 ∧ ¬ extra «rabbi-elazar-b-pedat» True 15 e := by
  unfold extra at *
  grind

end Talmud.CompletionDays
