import VerifiedTalmud.Catalog
/-! 7:4:1. Width in handbreadths for the plank in this Mishnah. Separate eruvin remain possible. -/
namespace Talmud.PlankAcrossCourts
open Catalog

def possible (single : Bool) (width : Nat) := single = false ∨ 4 ≤ width


theorem widen (w k : Nat) :
    possible true (w + k) ↔ 4 - w ≤ k := by simp [possible]; omega

theorem choices (w : Nat) :
    (possible false w ∧ ¬possible true w) ↔ w < 4 := by simp [possible]

end Talmud.PlankAcrossCourts
