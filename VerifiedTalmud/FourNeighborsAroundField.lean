import VerifiedTalmud.Catalog
/-! 37b:23. Assume at most one neighbor on each side, as the case describes. Count sides not occupied when k distinct sides are taken. The case of Rav Yehuda in Rav’s name leaves none. -/
namespace Talmud.FourNeighborsAroundField
open Catalog

def words : List String := ["והוינן", "בה", "לרבנן", "שפיר", "קאמר", "אדמון", "ואמר", "רב", "יהודה", "אמר", "רב", "הכא", "במאי", "עסקינן", "כגון", "שהקיפוה", "ארבעה", "בני", "אדם", "מארבע", "רוחות"]

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 5).take 1 = ["אדמון"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 3 = ["ואמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 8).take 3 = ["יהודה", "אמר", "רב"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «admon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 7 = ["כגון", "שהקיפוה", "ארבעה", "בני", "אדם", "מארבע", "רוחות"]) ∧
    (a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 1 → a+b+c+d = 4 → a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (inPassage «admon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 4 = ["לרבנן", "שפיר", "קאמר", "אדמון"]) ∧
    (k < 4 → 0 < 4 - k) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourNeighborsAroundField
