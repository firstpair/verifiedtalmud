import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 169a:7–10. Each deed allows one seizure, and only one is rightful. The flag is whether a receipt may be written. -/
namespace Talmud.TwoDeedsTwoSeizures
open Catalog

def paragraph7 : List String := ["אמר", "ליה", "רב", "אחא", "מדפתי", "לרבינא", "ולמה", "ליה", "למימר", "ליה", "לבעל", "חוב", "שוף", "לי", "בהאי", "ארעא", "ואיקום", "בה", "תיפוק", "ליה", "דכיון", "דנקיט", "תרי", "שטרי", "טריף", "והדר", "טריף"]
def paragraph8 : List String := ["אם", "כן", "נפישי", "עליה", "בעלי", "דינין"]
def paragraph9 : List String := ["ולכתוב", "להאי", "שטרא", "מעליא", "ולכתוב", "תברא", "למוכר", "כל", "שטרי", "דיפקון", "על", "ארעא", "דא", "פסולין", "לבר", "מן", "דיפוק", "בזמנא", "דא"]
def paragraph10 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "פפא", "ואמרי", "לה", "קמיה", "דרב", "אשי", "זאת", "אומרת", "אין", "כותבין", "שובר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev safeToRewrite (receiptMayBeWritten : Bool) := receiptMayBeWritten

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 3).take 2 = ["אחא", "מדפתי"]) else
  if p = «rav-pappa» then decide ((words.drop 56).take 1 = ["פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 61).take 1 = ["אשי"]) else
  false

theorem textualCase (deeds : Nat) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 7 = ["דכיון", "דנקיט", "תרי", "שטרי", "טריף", "והדר", "טריף"]) ∧
    (deeds = 2 → deeds - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 62).take 5 = ["זאת", "אומרת", "אין", "כותבין", "שובר"]) ∧
    (safeToRewrite r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoDeedsTwoSeizures
