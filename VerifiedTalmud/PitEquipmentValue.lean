import VerifiedTalmud.Catalog

namespace Talmud.PitEquipmentValue
open Catalog
set_option autoImplicit false

def values (p : Person) (a b n : Nat) (i : Prop) := p=«shmuel-(amora)» ∧ (i ∧ n=a+b ∨ ¬i ∧ n=a) ∨ p=«rabbi-yochanan-b-napacha» ∧ n=a

theorem difference (a b n m : Nat) (i : Prop) (x : values «shmuel-(amora)» a b n i) (y : values «rabbi-yochanan-b-napacha» a b m i) : (m<n ↔ i ∧ b>0) ∧ m≤n := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold values at *
  grind

theorem recover (a b n m : Nat) (x : values «shmuel-(amora)» a b n True) (y : values «rabbi-yochanan-b-napacha» a b m True) : n-m=b ∧ n>2*m ↔ b>a := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold values at *
  grind

end Talmud.PitEquipmentValue
