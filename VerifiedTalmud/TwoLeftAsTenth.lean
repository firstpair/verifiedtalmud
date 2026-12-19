import VerifiedTalmud.Catalog
/-! 60b:20–21. Disputed. Not to disqualification. -/
namespace Talmud.TwoLeftAsTenth
open Catalog

def paragraph20 : List String := ["יצאו", "שנים", "בעשירי", "תנא", "חדא", "ירעו", "ותנא", "חדא", "יקריבו", "ותניא", "אידך", "ימותו"]
def paragraph21 : List String := ["לא", "קשיא", "הא", "דתנא", "ירעו", "רבנן", "היא", "דאמרי", "אין", "מביאין", "קדשים", "לבית", "הפסול"]

def words : List String := paragraph20 ++ paragraph21
abbrev graze4887 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["יצאו", "שנים", "בעשירי"]) ∧
    (graze4887 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 5 = ["אין", "מביאין", "קדשים", "לבית", "הפסול"]) ∧
    (graze4887 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLeftAsTenth
