import VerifiedTalmud.Catalog

namespace Talmud.ChannelOpenings
open Catalog

/- SOURCE: Moed Katan 10b:8–9.
MODELING: Rava distinguishes channel configurations indicating fishing from those indicating cultivation. Count one upper and one lower opening on the described arrangement only. -/

def fishing (p : Person) (upper : Nat) (lower : Nat) := p=rava ∧ (upper=1 ∧ lower=1)

theorem criterion (upper : Nat) (lower : Nat) (h : upper+lower=2) : fishing rava upper lower ↔ upper=lower := by
  unfold fishing at *
  grind

theorem consequence (upper : Nat) (lower : Nat) : fishing rava upper (lower+1) ∧ ¬fishing rava upper lower ↔ upper=1 ∧ lower=0 := by
  unfold fishing at *
  grind

end Talmud.ChannelOpenings
