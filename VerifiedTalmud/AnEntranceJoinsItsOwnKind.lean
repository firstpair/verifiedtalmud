import VerifiedTalmud.Catalog
/-! 9a:13–14. The proposed restriction attaches to the undefined entrance opening onto a karmelit but fails to attach for the public domain. The undefined entrance joins the adjacent area of like kind. This models only the restriction arising from combination. -/
namespace Talmud.AnEntranceJoinsItsOwnKind
open Catalog

def paragraph13 : List String := ["אבל", "לרה\"ר", "מאי", "שרי", "יציבא", "בארעא", "וגיורא", "בשמי", "שמיא"]
def paragraph14 : List String := ["אין", "מצא", "מין", "את", "מינו", "וניעור"]

def words : List String := paragraph13 ++ paragraph14
abbrev joins410 (undefinedEntry karmelit : Bool) := undefinedEntry && karmelit

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "לרה\"ר", "מאי", "שרי"] ∧
     (words.drop 4).take 5 = ["יציבא", "בארעא", "וגיורא", "בשמי", "שמיא"]) ∧
    (joins410 true true = true ∧ joins410 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u k : Bool) :
    ((words.drop 9).take 6 = ["אין", "מצא", "מין", "את", "מינו", "וניעור"]) ∧
    (joins410 u k = true ↔ u = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases k <;> decide

end Talmud.AnEntranceJoinsItsOwnKind
