import VerifiedTalmud.Catalog

namespace Talmud.ValueSubstitution
open Catalog
set_option autoImplicit false

def value (p : Person) (v l a : Nat) := p=«rabbi-shimon-b-lakish» ∧ (a≤v ∧ a≤l ∧ (a=v ∨ a=l))

theorem leniency (v l a : Nat) (h : value «rabbi-shimon-b-lakish» v l a) : (a<v ↔ l<v) ∧ (a<l ↔ v<l) := by
  unfold value at *
  grind

theorem shortage (v l a : Nat) (h : value «rabbi-shimon-b-lakish» v l a) : v-a=v-l ∧ (v≤l → a=v) := by
  unfold value at *
  grind

end Talmud.ValueSubstitution
