import VerifiedTalmud.Catalog
/-! 118a:10–12. The flags say the offering has a fixed time, is compulsory, and is a meal offering. Rav Adda bar Ahava is not named: the catalog has two entries of that name and the passage does not decide between them. He holds that no meal offering is brought on a private altar at all, whatever its time or obligation. -/
namespace Talmud.PrivateAltarFixedTimes
open Catalog

def paragraph10 : List String := ["תני", "תנא", "קמיה", "דרב", "אדא", "בר", "אהבה", "אין", "בין", "במה", "גדולה", "לבמה", "קטנה", "אלא", "פסח", "וחובות", "הקבוע", "להן", "זמן", "(א\"ל", "יחיד", "חובות", "שקבוע", "להן", "זמן", "מנא", "ליה"]
def paragraph11 : List String := ["א\"ל", "אסמייה)", "א\"ל", "תתרגם", "מתניתך", "בעולת", "חובה", "דאיכא", "עולת", "נדבה", "דאי", "חטאת", "יחיד", "הוא", "חובות", "דקביע", "ליה", "זמן", "מי", "איכא"]
def paragraph12 : List String := ["ולוקמה", "במנחת", "חובה", "דהא", "איכא", "חביתין", "קא", "סבר", "אין", "מנחה", "בבמה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev onSmallAltar (fixedTime compulsory meal : Bool) : Bool := !meal && !(fixedTime && compulsory)

theorem textualCase  :
    ((words.drop 7).take 12 = ["אין", "בין", "במה", "גדולה", "לבמה", "קטנה", "אלא", "פסח", "וחובות", "הקבוע", "להן", "זמן"]) ∧
    (onSmallAltar true true false = false ∧ onSmallAltar false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 53).take 5 = ["קא", "סבר", "אין", "מנחה", "בבמה:"]) ∧
    (onSmallAltar a b true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PrivateAltarFixedTimes
