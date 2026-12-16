import VerifiedTalmud.Catalog
/-! 67a:1. Read Rava’s list from 66b through the final case of manumission. For a lien initially in force, any of the listed events removes it. The creditor may pursue other property. Assuming no payment accompanies the release, the outstanding amount remains the entire debt. -/
namespace Talmud.AReleasedLienAndARemainingDebt
open Catalog

def words : List String := ["ושחרור", "מפקיעין", "מידי", "שעבוד"]

abbrev lien318 (consecrated leaven freed : Bool) := !(consecrated || leaven || freed)
abbrev remaining318 (debt paid : Nat) := debt - paid

theorem textualCase (c l f : Bool) :
    ((words.drop 0).take 4 = ["ושחרור", "מפקיעין", "מידי", "שעבוד"]) ∧
    (lien318 c l f = false ↔ c = true ∨ l = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> cases f <;> decide

theorem consequence (d : Nat) :
    ((words.drop 1).take 3 = ["מפקיעין", "מידי", "שעבוד"]) ∧
    (remaining318 d 0 = d ∧ (0 < d → 0 < remaining318 d 0)) := by
  refine ⟨by decide, ?_⟩
  unfold remaining318
  omega

end Talmud.AReleasedLienAndARemainingDebt
