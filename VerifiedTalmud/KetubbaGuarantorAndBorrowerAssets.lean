import VerifiedTalmud.Catalog
/-! 49b:17–18. An ordinary guarantor of a marriage contract incurs no liability. The first flag distinguishes an unconditional undertaking, the second a view requiring assets, and the third the borrower’s assets. Both impose liability if the borrower had property at the undertaking. Only the first imposes it without property. -/
namespace Talmud.KetubbaGuarantorAndBorrowerAssets
open Catalog

def paragraph17 : List String := ["ותיפוק", "ליה", "דערב", "דכתובה", "לא", "משתעבד", "בקבלן"]
def paragraph18 : List String := ["הניחא", "למאן", "דאמר", "קבלן", "אף", "על", "גב", "דלית", "ליה", "נכסי", "ללוה", "משתעבד", "שפיר", "אלא", "למאן", "דאמר", "אי", "אית", "ליה", "משתעבד", "אי", "לית", "ליה", "לא", "משתעבד", "מאי", "איכא", "למימר"]

def words : List String := paragraph17 ++ paragraph18
abbrev bound (unconditional requiresAssets hasAssets : Bool) : Bool := unconditional && (!requiresAssets || hasAssets)

theorem textualCase (r p : Bool) :
    ((words.drop 2).take 4 = ["דערב", "דכתובה", "לא", "משתעבד"]) ∧
    (bound false r p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence (r : Bool) :
    ((words.drop 23).take 9 = ["אי", "אית", "ליה", "משתעבד", "אי", "לית", "ליה", "לא", "משתעבד"]) ∧
    (bound true r true = true ∧ bound true r false = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.KetubbaGuarantorAndBorrowerAssets
