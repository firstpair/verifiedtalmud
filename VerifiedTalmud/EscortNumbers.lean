import VerifiedTalmud.Catalog

namespace Talmud.EscortNumbers
open Catalog
set_option autoImplicit false

def enough (p : Person) (a : Prop) (n s : Nat) := p=«rav» ∧ (6000≤s ∧ s≤n ∧ ((a ∧ 12000+s≤n) ∨ (¬a ∧ 13000≤n)))

theorem gap (n : Nat) : (enough «rav» False n 6000 ∧ ¬ enough «rav» True n 6000) ↔ 13000≤n ∧ n<18000 := by
  unfold enough at *
  grind

theorem addition (n : Nat) (x : enough «rav» False n 6000) : enough «rav» True (n+5000) 6000 ∧ (enough «rav» True n 6000 ↔ 18000≤n) := by
  unfold enough at *
  grind

end Talmud.EscortNumbers
