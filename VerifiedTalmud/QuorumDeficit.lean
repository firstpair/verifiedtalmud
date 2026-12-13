import VerifiedTalmud.Catalog

namespace Talmud.QuorumDeficit
open Catalog

/- SOURCE: Megillah 23b:6.
MODELING: Yohanan’s ten-person minimum. Count eligible participants once, restricting departures to those present. -/

def quorum (p : Person) (present : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 10≤present

theorem replacementThreshold (present : Nat) (arrive : Nat) (leave : Nat) : leave≤present → (quorum «rabbi-yochanan-b-napacha» (present-leave+arrive) ↔ 10+leave-present≤arrive) := by
  unfold quorum at *
  grind

theorem lostQuorum (present : Nat) (leave : Nat) : quorum «rabbi-yochanan-b-napacha» present → (¬quorum «rabbi-yochanan-b-napacha» (present-leave) ↔ present-10<leave) := by
  unfold quorum at *
  grind

end Talmud.QuorumDeficit
