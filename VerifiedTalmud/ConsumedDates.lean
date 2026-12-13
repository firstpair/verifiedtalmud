import VerifiedTalmud.Catalog

namespace Talmud.ConsumedDates
open Catalog
set_option autoImplicit false

def difficulty (p : Person) (a b c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ ((a ≥ c ∨ b ≥ c) ∧ b<c ∧ 0<c)

theorem early (a b c : Nat) (x : difficulty «rabbi-yochanan-b-napacha» a b c) : c≤a ∧ c≤a+b ∧ ¬difficulty «rabbi-yochanan-b-napacha» b a c := by
  unfold difficulty at *
  grind

theorem growth (a b c k : Nat) (x : difficulty «rabbi-yochanan-b-napacha» a b c) : difficulty «rabbi-yochanan-b-napacha» (a+k) b c ∧ (difficulty «rabbi-yochanan-b-napacha» a (b+k) c ↔ b+k<c) := by
  unfold difficulty at *
  grind

end Talmud.ConsumedDates
