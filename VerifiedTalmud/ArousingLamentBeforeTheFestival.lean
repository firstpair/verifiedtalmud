import VerifiedTalmud.Catalog
/-! 8a:17–18. The number counts the days before the Festival, the flag marks a lament for the dead. Rav explains it by the lament of the West, “Let his people weep, all the bitter of heart”; within the period it is forbidden, and without a lament nothing is. The mishna sets thirty days: on the thirtieth day before the Festival a lament is still forbidden, on the thirty-first it is not. -/
namespace Talmud.ArousingLamentBeforeTheFestival
open Catalog

def paragraph17 : List String := ["ולא", "יערער", "על", "מתו:", "מאי", "לא", "יערער", "על", "מתו", "אמר", "רב", "כד", "הדר", "ספדנא", "במערבא", "אמרי", "יבכון", "עמיה", "כל", "מרירי", "ליבא:"]
def paragraph18 : List String := ["קודם", "הרגל", "שלשים", "יום:", "מאי", "שנא", "שלשים", "יום"]

def words : List String := paragraph17 ++ paragraph18
abbrev lamentForbidden (daysBeforeFestival : Nat) (lament : Bool) : Bool := lament && decide (daysBeforeFestival ≤ 30)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "כד"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 16).take 5 = ["יבכון", "עמיה", "כל", "מרירי", "ליבא:"]) ∧
    (lamentForbidden 10 true = true ∧ lamentForbidden 10 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 21).take 4 = ["קודם", "הרגל", "שלשים", "יום:"]) ∧
    (lamentForbidden 30 true = true ∧ lamentForbidden 31 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArousingLamentBeforeTheFestival
