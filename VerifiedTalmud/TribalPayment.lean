import VerifiedTalmud.Catalog

namespace Talmud.TribalPayment
open Catalog
set_option autoImplicit false

def recipient (p : Person) (a t n : Nat) := (p=«rabbi-yochanan-b-napacha» ∧ t=a ∧ n=0) ∨ (p=«rabbi-shimon-b-lakish» ∧ n=a ∧ t=0)

theorem conserved (a t n : Nat) (x : recipient «rabbi-yochanan-b-napacha» a t n ∨ recipient «rabbi-shimon-b-lakish» a t n) : t+n=a ∧ (t=0 ∨ n=0) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold recipient at *
  grind

theorem conflict (a t n : Nat) : (recipient «rabbi-yochanan-b-napacha» a t n ∧ recipient «rabbi-shimon-b-lakish» a t n) ↔ a=0 ∧ t=0 ∧ n=0 := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold recipient at *
  grind

end Talmud.TribalPayment
