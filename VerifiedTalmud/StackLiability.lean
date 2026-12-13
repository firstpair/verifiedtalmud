import VerifiedTalmud.Catalog

namespace Talmud.StackLiability
open Catalog
set_option autoImplicit false

def award (p : Person) (c s r n : Nat) := (p=«rabbi-shimon-b-lakish» ∧ n=2*c+s) ∨ (p=«rabbi-yochanan-b-napacha» ∧ n=2*c+2*s+r)

theorem gap (c s r x y : Nat) (a : award «rabbi-shimon-b-lakish» c s r x) (b : award «rabbi-yochanan-b-napacha» c s r y) : y-x=s+r ∧ (x=y ↔ s=0 ∧ r=0) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold award at *
  grind

theorem doubleAward (c s r x y : Nat) (a : award «rabbi-shimon-b-lakish» c s r x) (b : award «rabbi-yochanan-b-napacha» c s r y) : (2*x=y ↔ r=2*c) ∧ (2*x<y ↔ 2*c<r) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold award at *
  grind

end Talmud.StackLiability
