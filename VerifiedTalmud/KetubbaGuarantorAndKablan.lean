import VerifiedTalmud.Catalog
/-! 174b:14–15. A plain guarantor of a ketubba is not bound, so he must have been a kablan, a direct guarantor. On one view a kablan of a ketubba is bound even if the husband has nothing; on the other only if he has property. The flags mark a kablan, the first view and the husband’s property. -/
namespace Talmud.KetubbaGuarantorAndKablan
open Catalog

def paragraph14 : List String := ["והא", "ערב", "הוא", "[וקיימא", "לן]", "ערב", "דכתובה", "לא", "משתעבד", "קבלן", "הוה"]
def paragraph15 : List String := ["הניחא", "למ\"ד", "קבלן", "דכתובה", "אע\"ג", "דלית", "ליה", "נכסי", "לבעל", "משתעבד", "שפיר", "אלא", "למאן", "דאמר", "אי", "אית", "ליה", "משתעבד", "אי", "לית", "ליה", "לא", "משתעבד", "מאי", "איכא", "למימר"]

def words : List String := paragraph14 ++ paragraph15
abbrev bound (isKablan firstView husbandHasProperty : Bool) : Bool := isKablan && (firstView || husbandHasProperty)

theorem textualCase (f h : Bool) :
    ((words.drop 5).take 6 = ["ערב", "דכתובה", "לא", "משתעבד", "קבלן", "הוה"]) ∧
    (bound false f h = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence  :
    ((words.drop 15).take 6 = ["אע\"ג", "דלית", "ליה", "נכסי", "לבעל", "משתעבד"]) ∧
    (bound true true false = true ∧ bound true false false = false ∧ bound true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KetubbaGuarantorAndKablan
