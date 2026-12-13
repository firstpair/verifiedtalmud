import VerifiedTalmud.Catalog

namespace Talmud.SharedMinimum
open Catalog
set_option autoImplicit false

def consistent (p : Person) (m e k : Prop) := p=«rabbi-elazar-b-pedat» ∧ m → e ∧ k

theorem exclude (e k : Prop) : ¬consistent «rabbi-elazar-b-pedat» True e k ↔ ¬e ∨ ¬k := by
  unfold consistent at *
  grind

theorem underdetermined (e k : Prop) : consistent «rabbi-elazar-b-pedat» True e k ∧ consistent «rabbi-elazar-b-pedat» False e k ↔ e ∧ k := by
  unfold consistent at *
  grind

end Talmud.SharedMinimum
