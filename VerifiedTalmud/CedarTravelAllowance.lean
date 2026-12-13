import VerifiedTalmud.Catalog

namespace Talmud.CedarTravelAllowance
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 5:7:3.
MODELING: Model Yohanan's Lebanon interval by adding travel and fixed work time. Count expiry inclusively and hold all other grounds fixed. -/

def expired (p : Person) (elapsed : Nat) (felling : Nat) (near : Nat) := p=«rabbi-yochanan-b-napacha» ∧ felling+near≤elapsed

theorem asymmetry (elapsed : Nat) (felling : Nat) (near : Nat) (far : Nat) : near<far → (expired «rabbi-yochanan-b-napacha» elapsed felling near ∧ ¬expired «rabbi-yochanan-b-napacha» elapsed felling far ↔ felling+near≤elapsed ∧ elapsed<felling+far) := by
  unfold expired at *
  grind

theorem earliestDisagreement (felling : Nat) (near : Nat) (far : Nat) : expired «rabbi-yochanan-b-napacha» (felling+near) felling near ∧ ¬expired «rabbi-yochanan-b-napacha» (felling+near) felling far ↔ near<far := by
  unfold expired at *
  grind

end Talmud.CedarTravelAllowance
