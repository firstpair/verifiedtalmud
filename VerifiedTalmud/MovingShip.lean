import VerifiedTalmud.Catalog

namespace Talmud.MovingShip
open Catalog

/- SOURCE: Bava Batra 75b:13–15.
MODELING: Compare Rav and Shmuel on a ship, with a positive length measured in integer subdivisions. The two replies resist transferring the animal criteria directly. -/

def someMotion (p : Person) (distance : Nat) := p=rav ∧ 0<distance

def fullMotion (p : Person) (distance : Nat) (length : Nat) := p=«shmuel-(amora)» ∧ length≤distance

theorem intermediateMotion (distance : Nat) (length : Nat) : someMotion rav distance ∧ ¬fullMotion «shmuel-(amora)» distance length ↔ 0<distance ∧ distance<length := by
  unfold someMotion fullMotion at *
  grind

theorem whenSuchATestExists (length : Nat) : (∃ d, someMotion rav d ∧ ¬fullMotion «shmuel-(amora)» d length) ↔ 1<length := by
  unfold someMotion fullMotion
  constructor
  · rintro ⟨d,h,g⟩
    grind
  · intro h
    exact ⟨1, by grind⟩

end Talmud.MovingShip
