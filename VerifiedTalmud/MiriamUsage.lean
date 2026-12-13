import VerifiedTalmud.Catalog

namespace Talmud.MiriamUsage
open Catalog

/- SOURCE: Gittin 34b:6.
MODELING: Model the Nehardean preference by strict frequency between these two names. Leave ties open. No identification with biblical namesakes. -/

def primary (miriam : Nat) (sara : Nat) := miriam>sara

theorem robustLead (miriam : Nat) (sara : Nat) (added : Nat) : primary miriam sara → (primary miriam (sara+added) ↔ added<miriam-sara) := by
  unfold primary at *
  grind

theorem firstReversal (miriam : Nat) (sara : Nat) (added : Nat) : primary miriam sara → added=miriam-sara → miriam=sara+added ∧ primary (sara+added+1) miriam := by
  unfold primary at *
  grind

end Talmud.MiriamUsage
