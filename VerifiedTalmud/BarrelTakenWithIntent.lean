import VerifiedTalmud.Catalog
/-! 41a:8–10. The flags record whether a loss is required and whether one occurred. This follows the dispute as the passage frames it. Compare the two positions for a case without loss. -/
namespace Talmud.BarrelTakenWithIntent
open Catalog

def paragraph8 : List String := ["תרגמה", "רבי", "יעקב", "בר", "אבא", "קמיה", "דרב", "שנטלה", "על", "מנת", "לגוזלה"]
def paragraph9 : List String := ["תרגמה", "ר'", "נתן", "בר", "אבא", "קמיה", "דרב", "שנטלה", "ע\"מ", "לשלוח", "בה", "יד"]
def paragraph10 : List String := ["במאי", "קמיפלגי", "בשליחות", "יד", "צריכה", "חסרון", "מאן", "דאמר", "לגוזלה", "קסבר", "שליחות", "יד", "צריכה", "חסרון", "ומ\"ד", "לשלוח", "בה", "יד", "קסבר", "שליחות", "יד", "אינה", "צריכה", "חסרון"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev liable (needsLoss loss : Bool) := !needsLoss || loss

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["קמיה", "דרב"]) else
  if p = «rebbi-nathan-b-abba» then decide ((words.drop 13).take 3 = ["נתן", "בר", "אבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-nathan-b-abba» = true ∧
     (words.drop 7).take 4 = ["שנטלה", "על", "מנת", "לגוזלה"] ∧
     (words.drop 7).take 1 = ["שנטלה"]) ∧
    (liable true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-nathan-b-abba» = true ∧
     (words.drop 33).take 4 = ["שליחות", "יד", "צריכה", "חסרון"] ∧
     (words.drop 42).take 5 = ["שליחות", "יד", "אינה", "צריכה", "חסרון"]) ∧
    (liable n false = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BarrelTakenWithIntent
