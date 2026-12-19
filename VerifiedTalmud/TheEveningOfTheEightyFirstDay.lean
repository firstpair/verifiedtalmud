import VerifiedTalmud.Catalog
/-! 2b:15. In Mar Zutra’s objection, hold daytime liability fixed and compare the stated offerings for the preceding evening. The two schools differ only there. On a two-period reading, Beit Hillel’s comparison contrasts or with the day of the same date. Only the night fits a distinct period while retaining the same liability on their view. -/
namespace Talmud.TheEveningOfTheEightyFirstDay
open Catalog

def words : List String := ["מיתיבי", "מר", "זוטרא"]

def context2bp15 : List String := ["מיתיבי", "מר", "זוטרא"]
def context3ap1 : List String := ["המפלת", "אור", "לשמונים", "ואחד", "בית", "שמאי", "פוטרין", "מקרבן", "ובית", "הלל", "מחייבים"]
def context3ap2 : List String := ["אמרו", "(להן)", "בית", "הלל", "לבית", "שמאי", "מאי", "שנא", "אור", "שמנים", "ואחד", "מיום", "שמנים", "ואחד", "אם", "שיוה", "לו", "לטומאה", "לא", "ישוה", "לו", "לקרבן", "מדקאמר", "ב\"ה", "לב\"ש", "מאי", "שנא", "אור", "שמונים", "ואחד", "מיום", "שמונים", "ואחד", "שמע", "מינה", "אור", "אורתא", "הוא", "שמע", "מינה"]
inductive Period where
  | night | day
  deriving DecidableEq
def newOffering (hillel : Bool) (p : Period) := hillel || p == .day
def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((context2bp15.drop 1).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (p : Period) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 0).take 3 = ["מיתיבי", "מר", "זוטרא"]) ∧
    (((context3ap1.drop 0).take 11 = ["המפלת", "אור", "לשמונים", "ואחד", "בית", "שמאי", "פוטרין", "מקרבן", "ובית", "הלל", "מחייבים"]) ∧ (newOffering false p ≠ newOffering true p ↔ p = .night)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Period) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 0).take 3 = ["מיתיבי", "מר", "זוטרא"]) ∧
    (((context3ap1.drop 0).take 11 = ["המפלת", "אור", "לשמונים", "ואחד", "בית", "שמאי", "פוטרין", "מקרבן", "ובית", "הלל", "מחייבים"] ∧ (context3ap2.drop 25).take 8 = ["מאי", "שנא", "אור", "שמונים", "ואחד", "מיום", "שמונים", "ואחד"] ∧ (context3ap2.drop 33).take 7 = ["שמע", "מינה", "אור", "אורתא", "הוא", "שמע", "מינה"]) ∧ ((p ≠ .day ∧ newOffering true p = newOffering true .day) ↔ p = .night)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheEveningOfTheEightyFirstDay
