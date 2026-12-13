import VerifiedTalmud.Catalog

namespace Talmud.PrivatePremisesDamages
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 2:7:2.
MODELING: For the domain of the injured party compare Tarfon's award with the sages' award in units permitting an exact half. No statement about other domains follows. -/

def tarfon (p : Person) (loss : Nat) (full : Nat) := p=«rabbi-tarfon» ∧ full=loss

def sages (loss : Nat) (half : Nat) := 2*half=loss

theorem zeroBoundary (loss : Nat) (full : Nat) (half : Nat) : tarfon «rabbi-tarfon» loss full → sages loss half → (full=half ↔ loss=0) := by
  unfold tarfon sages at *
  grind

theorem differentialCompensation (loss : Nat) (full : Nat) (half : Nat) : tarfon «rabbi-tarfon» loss full → sages loss half → full-half=half ∧ (0<loss → half<full) := by
  unfold tarfon sages at *
  grind

end Talmud.PrivatePremisesDamages
