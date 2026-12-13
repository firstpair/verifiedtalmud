import VerifiedTalmud.Catalog

namespace Talmud.RequestedFind
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 1:3:1–2.
MODELING: Isaac distinguishes a request for delivery from one for acquisition on the rider’s behalf. Compare the finder’s own pre-delivery claim only. -/

def personal (p : Person) (acquire : Prop) (claimed : Nat) (handed : Nat) := p=«rabbi-yitzhak» ∧ (¬acquire ∧ claimed<handed)

theorem criterion (claimed : Nat) (handed : Nat) : personal «rabbi-yitzhak» False claimed handed ∧ ¬personal «rabbi-yitzhak» True claimed handed ↔ claimed<handed := by
  unfold personal at *
  grind

theorem consequence (acquire : Prop) (claimed : Nat) (handed : Nat) (h : ¬acquire) : ¬personal «rabbi-yitzhak» acquire claimed handed ↔ handed≤claimed := by
  unfold personal at *
  grind

end Talmud.RequestedFind
