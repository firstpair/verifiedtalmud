import VerifiedTalmud.Catalog

namespace Talmud.TitheRetail
open Catalog
set_option autoImplicit false

def redemption (p : Person) (b s x : Nat) := (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish») ∧ b≤s ∧ x=b

theorem saving (b s x y : Nat) (h : redemption «rabbi-yochanan-b-napacha» b s x) (k : redemption «rabbi-shimon-b-lakish» b s y) : x=y ∧ x+(s-y)=s := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold redemption at *
  grind

theorem coincide (b s : Nat) (h : b≤s) : (redemption «rabbi-yochanan-b-napacha» b s s ∨ redemption «rabbi-shimon-b-lakish» b s s) ↔ s=b := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold redemption at *
  grind

end Talmud.TitheRetail
