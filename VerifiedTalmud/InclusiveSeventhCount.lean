import VerifiedTalmud.Catalog
/-! 24b:7. Number the days one through seven. This is the principle Rav adopts from Rabbi. Number the Jubilee year j and start from year s. Including the Jubilee year adds one to the difference. -/
namespace Talmud.InclusiveSeventhCount
open Catalog

def words : List String := ["אמר", "לך", "רב", "הא", "מני", "רבנן", "היא", "ואנא", "דאמרי", "כרבי", "דאמר", "ראשון", "וראשון", "בכלל", "שביעי", "ושביעי", "בכלל", "הכא", "נמי", "בשנת", "ושנת", "היובל", "בכלל"]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "לך", "רב"]) else
  if p = «rabi» then decide ((words.drop 9).take 2 = ["כרבי", "דאמר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 6 = ["ראשון", "וראשון", "בכלל", "שביעי", "ושביעי", "בכלל"]) ∧
    (a = 1 → b = 7 → b - a + 1 = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s j : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 19).take 4 = ["בשנת", "ושנת", "היובל", "בכלל"]) ∧
    (s ≤ j → (j - s) + 1 = j + 1 - s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InclusiveSeventhCount
