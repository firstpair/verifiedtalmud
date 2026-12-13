import VerifiedTalmud.Catalog
/-! 12b:4. The distinction here is literary. The speech of Rav Idi bar Avin does not identify which namesake is speaking, and the account is not medical guidance. -/
namespace Talmud.TwoHorizonsOfTheWaspAccount
open Catalog

def words : List String := ["אמר", "רב", "אידי", "בר", "אבין", "האי", "מאן", "דבלע", "זיבורא", "מחייא", "לא", "חיי", "מיהו", "לשקייה", "רביעתא", "דחלא", "שמגז", "אפשר", "דחיי", "פורתא", "עד", "דמפקיד", "אביתיה"]

def consistent (brief lasting : Bool) := !lasting || brief

theorem shortTerm (brief : Bool) :
    ((words.drop 0).take 5 = ["אמר", "רב", "אידי", "בר", "אבין"] ∧
     (words.drop 9).take 3 = ["מחייא", "לא", "חיי"] ∧
     (words.drop 17).take 3 = ["אפשר", "דחיי", "פורתא"]) ∧
    (consistent brief false = true) := by
  refine ⟨by decide, ?_⟩
  cases brief <;> decide

theorem distinguish (b l : Bool) :
    ((words.drop 17).take 6 = ["אפשר", "דחיי", "פורתא", "עד", "דמפקיד", "אביתיה"]) ∧
    (consistent b l = true → b ≠ l → b = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

end Talmud.TwoHorizonsOfTheWaspAccount
