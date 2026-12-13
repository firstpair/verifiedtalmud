import VerifiedTalmud.Catalog

namespace Talmud.RiderOrLeader
open Catalog

/- SOURCE: Bava Metzia 8b:1–3.
MODELING: Shmuel's report is recalled as exactly one acquisition. The Gemara rejects uncertainty about a lone leader and considers simultaneous claimants instead. -/

def memory (p : Person) (rider : Prop) (leader : Prop) := p=«shmuel-(amora)» ∧ (rider ↔ ¬leader)

theorem underAGuaranteedLeader (rider : Prop) (leader : Prop) : leader → (memory «shmuel-(amora)» rider leader ↔ ¬rider) := by
  unfold memory at *
  grind

theorem whyAContestMatters  : memory «shmuel-(amora)» True False ∧ memory «shmuel-(amora)» False True ∧ ¬memory «shmuel-(amora)» True True := by
  unfold memory at *
  grind

end Talmud.RiderOrLeader
