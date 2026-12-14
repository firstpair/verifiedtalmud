import VerifiedTalmud.Catalog

namespace Talmud.EshelLexicalScope
open Catalog
set_option autoImplicit false

def alternatives (p : Person) (o i t s : Prop) := p=«rabbi-shimon-b-lakish» ∧ (o ∧ t ∧ (t → i) ∧ (s → ¬i))

theorem ambiguity (o i t s : Prop) (h : alternatives «rabbi-shimon-b-lakish» o i t s) : o ∧ i ∧ ¬s := by
  unfold alternatives at *
  grind

theorem limit (o i : Prop) : alternatives «rabbi-shimon-b-lakish» o i True False ↔ o ∧ i := by
  unfold alternatives at *
  grind

end Talmud.EshelLexicalScope
