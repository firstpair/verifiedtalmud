import VerifiedTalmud.Catalog

namespace Talmud.PenitentRank
open Catalog
set_option autoImplicit false

def rank (p : Person) (t r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ t<r ∨ p=«rabbi-abahu» ∧ r<t

theorem incompatible (t r : Nat) : ¬(rank «rabbi-yochanan-b-napacha» t r ∧ rank «rabbi-abahu» t r) ∧ (¬ rank «rabbi-yochanan-b-napacha» t r ∧ ¬ rank «rabbi-abahu» t r ↔ t=r) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-abahu» := by decide
  unfold rank at *
  grind

theorem stable (t r k : Nat) : (rank «rabbi-yochanan-b-napacha» (t+k) (r+k) ↔ rank «rabbi-yochanan-b-napacha» t r) ∧ (rank «rabbi-abahu» (t+k) (r+k) ↔ rank «rabbi-yochanan-b-napacha» r t) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-abahu» := by decide
  unfold rank at *
  grind

end Talmud.PenitentRank
