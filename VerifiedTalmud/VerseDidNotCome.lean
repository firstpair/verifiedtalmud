import VerifiedTalmud.Catalog
/-! 7a:7–8. Asked. Asked. -/
namespace Talmud.VerseDidNotCome
open Catalog

def paragraph7 : List String := ["א\"כ", "מאי", "לא", "בא", "הכתוב"]
def paragraph8 : List String := ["ועוד", "מאי", "ק\"ו", "להקדש"]

def words : List String := paragraph7 ++ paragraph8
abbrev asked5338 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["א\"כ", "מאי", "לא", "בא", "הכתוב"]) ∧
    (asked5338 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["ועוד", "מאי", "ק\"ו", "להקדש"]) ∧
    (asked5338 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VerseDidNotCome
