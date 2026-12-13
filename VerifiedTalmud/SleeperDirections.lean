import VerifiedTalmud.Catalog

namespace Talmud.SleeperDirections
open Catalog
set_option autoImplicit false

def reaches (p : Person) (east west : Nat) :=
  (p = «rabbi-yohanan-b-nuri» ∧ east ≤ 2000 ∧ west ≤ 2000) ∨
  (p = «rabbi-eliezer-b-hyrcanus» ∧ east ≤ 2 ∧ west ≤ 2) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ ((east ≤ 4 ∧ west = 0) ∨ (west ≤ 4 ∧ east = 0)))

theorem bothShort (x y : Nat) :
    (reaches «rabbi-eliezer-b-hyrcanus» x y ∧ reaches «rabbi-yehudah-b-ilai» x y) ↔ x + y ≤ 2 ∧ (x = 0 ∨ y = 0) := by
  simp [reaches, show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehudah-b-ilai» by decide, show «rabbi-yehudah-b-ilai» ≠ «rabbi-eliezer-b-hyrcanus» by decide,
    show «rabbi-yehudah-b-ilai» ≠ «rabbi-yohanan-b-nuri» by decide, show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yohanan-b-nuri» by decide]
  omega

theorem symmetric (n : Nat) :
    (reaches «rabbi-yohanan-b-nuri» n n ∧ ¬reaches «rabbi-eliezer-b-hyrcanus» n n) ↔ 3 ≤ n ∧ n ≤ 2000 := by
  simp [reaches, show «rabbi-yohanan-b-nuri» ≠ «rabbi-yehudah-b-ilai» by decide,
    show «rabbi-yohanan-b-nuri» ≠ «rabbi-eliezer-b-hyrcanus» by decide, show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehudah-b-ilai» by decide,
    show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yohanan-b-nuri» by decide]
  omega

end Talmud.SleeperDirections
