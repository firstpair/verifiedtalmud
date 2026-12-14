import VerifiedTalmud.Catalog
/-! 23b:1–3. The first two flags mark an unconditional guarantor and a debt as against a marriage contract. The last two mark a borrower with assets and the stricter view. That depends on which of the two views is followed. The Rav Huna of this case is the son of Moshe bar Atzrei and is not linked. -/
namespace Talmud.GuarantorAndContractorBound
open Catalog

def paragraph1 : List String := ["קבלן", "הוה", "הניחא", "למאן", "דאמר", "קבלן", "אע\"ג", "דלית", "ליה", "נכסים", "ללוה", "משתעבד", "אלא", "למ\"ד", "אית", "ליה", "משתעבד", "לית", "ליה", "לא", "משתעבד", "מאי", "איכא", "למימר"]
def paragraph2 : List String := ["איבעית", "אימא", "רב", "הונא", "הוה", "ליה", "ואישתדוף", "ואיבעית", "אימא", "אבא", "לגביה", "בריה", "שעבדה", "משעבד", "נפשיה"]
def paragraph3 : List String := ["דאיתמר", "ערב", "דכתובה", "דברי", "הכל", "לא", "משתעבד", "קבלן", "דבעל", "חוב", "דברי", "הכל", "משתעבד", "ערב", "דבעל", "חוב", "וקבלן", "דכתובה", "פליגי", "איכא", "למאן", "דאמר", "אית", "ליה", "נכסי", "ללוה", "משתעבד", "לית", "ליה", "לא", "משתעבד", "ואיכא", "למאן", "דאמר", "אע\"ג", "דלית", "ליה", "משתעבד"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev bound (contractor forDebt borrowerHasAssets strict : Bool) : Bool := if contractor && forDebt then true else if !contractor && !forDebt then false else borrowerHasAssets || strict

theorem textualCase (a s : Bool) :
    ((words.drop 40).take 12 = ["ערב", "דכתובה", "דברי", "הכל", "לא", "משתעבד", "קבלן", "דבעל", "חוב", "דברי", "הכל", "משתעבד"]) ∧
    (bound true true a s = true ∧ bound false false a s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 61).take 9 = ["אית", "ליה", "נכסי", "ללוה", "משתעבד", "לית", "ליה", "לא", "משתעבד"] ∧
     (words.drop 74).take 3 = ["דלית", "ליה", "משתעבד"]) ∧
    (bound true false false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GuarantorAndContractorBound
