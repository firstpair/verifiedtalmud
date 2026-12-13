import VerifiedTalmud.Catalog

namespace Talmud.FestivalRecipients
open Catalog

/- SOURCE: Beitzah 20b:7.
MODELING: Compare only the two schools’ readings of the restriction for recipients. Assume sacred and expressly excluded recipients never coincide. -/

def shammaiObjection (sacred : Prop) := sacred

def hillelObjection (otherExcluded : Prop) := otherExcluded

theorem sacredBranch (sacred : Prop) (otherExcluded : Prop) : ¬(sacred ∧ otherExcluded) → sacred → shammaiObjection sacred ∧ ¬hillelObjection otherExcluded := by
  unfold shammaiObjection hillelObjection at *
  grind

theorem residualScope (sacred : Prop) (otherExcluded : Prop) : ¬(sacred ∧ otherExcluded) → ((shammaiObjection sacred ↔ hillelObjection otherExcluded) ↔ ¬sacred ∧ ¬otherExcluded) := by
  unfold shammaiObjection hillelObjection at *
  grind

end Talmud.FestivalRecipients
