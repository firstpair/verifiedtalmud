import VerifiedTalmud.Catalog

namespace Talmud.PublicFastLists
open Catalog

/- SOURCE: Megillah 22a:17–18.
MODELING: Test the public fast dilemma on the two proposed counts only. The first policy counts an additional offering and the second also recognizes additional prayer. The opposed omissions from the lists do not choose between these policies. -/

def byOffering (readers : Nat) (offering : Prop) := (offering ∧ readers=4) ∨ (¬offering ∧ readers=3)

def byAddition (readers : Nat) (offering : Prop) (extraPrayer : Prop) := ((offering ∨ extraPrayer) ∧ readers=4) ∨ (¬offering ∧ ¬extraPrayer ∧ readers=3)

theorem discriminatingOccasion (readers : Nat) (offering : Prop) (extraPrayer : Prop) : 3≤readers → readers≤4 → (¬(byOffering readers offering ↔ byAddition readers offering extraPrayer) ↔ extraPrayer ∧ ¬offering) := by
  unfold byOffering byAddition at *
  grind

theorem identifyingAPolicy (readers : Nat) (offering : Prop) (extraPrayer : Prop) : extraPrayer → ¬offering → byOffering readers offering ∨ byAddition readers offering extraPrayer → (byAddition readers offering extraPrayer ↔ readers=4) ∧ (byOffering readers offering ↔ readers=3) := by
  unfold byOffering byAddition at *
  grind

end Talmud.PublicFastLists
