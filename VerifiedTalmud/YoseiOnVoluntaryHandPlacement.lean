import VerifiedTalmud.Catalog
/-! 96b:1. He treats the rite as optional for women. A voluntary rite may be performed without an obligation. With no duty, permission in this model depends on whether voluntary performance is recognized. No further rites are decided here. -/
namespace Talmud.YoseiOnVoluntaryHandPlacement
open Catalog

def words : List String := ["כרבי", "יוסי", "דאמר", "נשים", "סומכות", "רשות"]

abbrev permitted (required voluntary : Bool) := required || voluntary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["כרבי", "יוסי", "דאמר", "נשים", "סומכות", "רשות"]) ∧
    (permitted false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 3 = ["נשים", "סומכות", "רשות"]) ∧
    (permitted false v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.YoseiOnVoluntaryHandPlacement
