import VerifiedTalmud.Catalog

namespace Talmud.PublicEdges
open Catalog
set_option autoImplicit false

def borders (p : Person) (adjacent : Nat) :=
  1 ≤ adjacent ∧ (p = «rabbi-yochanan-b-napacha» ∨ adjacent = 4)

theorem gap (n : Nat) (rectangle : n ≤ 4) :
    borders «rabbi-yochanan-b-napacha» n ∧ ¬borders «rabbi-shimon-b-lakish» n ↔ 1 ≤ n ∧ n ≤ 3 := by
  simp [borders,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]
  omega

theorem loss (n : Nat) :
    borders «rabbi-yochanan-b-napacha» (4-n) ∧ ¬borders «rabbi-shimon-b-lakish» (4-n) ↔
    0 < n ∧ n < 4 := by
  rw [gap _ (by omega)]
  omega

end Talmud.PublicEdges
