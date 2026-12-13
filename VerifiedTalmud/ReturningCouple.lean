import VerifiedTalmud.Catalog

namespace Talmud.ReturningCouple
open Catalog
set_option autoImplicit false

def account (p : Person) (s c o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (o → ¬s) ∧ (c → s)

theorem exclude (s c o : Prop) (x : account «rabbi-yochanan-b-napacha» s c o) (a : c) : ¬o ∧ s := by
  unfold account at *
  grind

theorem absence (s c : Prop) : account «rabbi-yochanan-b-napacha» s c True ∧ account «rabbi-yochanan-b-napacha» s c False ↔ ¬s ∧ ¬c := by
  unfold account at *
  grind

end Talmud.ReturningCouple
