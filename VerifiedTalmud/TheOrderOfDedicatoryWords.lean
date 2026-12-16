import VerifiedTalmud.Catalog
/-! 10a:14. The baraita continues on 10b. A speaker who stops after the first expression has not uttered the name in isolation if the offering comes first. The specific risk is a change of mind between the two parts of the declaration. -/
namespace Talmud.TheOrderOfDedicatoryWords
open Catalog

def words : List String := ["ותניא", "רבי", "שמעון", "אומר"]

abbrev unfinished244 (offeringFirst stopped : Bool) := !offeringFirst && stopped

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["ותניא", "רבי", "שמעון", "אומר"]) ∧
    (unfinished244 true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 3 = ["רבי", "שמעון", "אומר"]) ∧
    (unfinished244 false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheOrderOfDedicatoryWords
