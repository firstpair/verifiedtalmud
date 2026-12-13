import VerifiedTalmud.Catalog

namespace Talmud.FirstbornInterest
open Catalog

/- SOURCE: Bava Batra 124b:11–14.
MODELING: Use one ordinary share of each component as unit. Compare the extra portion in the transmitted distinction with Rabbi's treatment of principal and interest alike. -/

def sent (principal : Nat) (extra : Nat) := extra=principal

def both (p : Person) (principal : Nat) (interest : Nat) (extra : Nat) := p=rabi ∧ extra=principal+interest

theorem concealedDivergence (principal : Nat) (interest : Nat) (extra : Nat) : sent principal extra → (both rabi principal interest extra ↔ interest=0) := by
  unfold sent both at *
  grind

theorem observedSurplus (principal : Nat) (interest : Nat) (extra : Nat) : sent principal extra ∨ both rabi principal interest extra → principal<extra → both rabi principal interest extra ∧ extra-principal=interest ∧ 0<interest := by
  unfold sent both at *
  grind

end Talmud.FirstbornInterest
