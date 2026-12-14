import VerifiedTalmud.Catalog
/-! 36a:20–21. The flags mark an intended result and an inevitable one. Start with a result that is not inevitable. Abaye and Rava both report that Rabbi Shimon concedes this case. -/
namespace Talmud.InevitableResultConcession
open Catalog

def paragraph20 : List String := ["במאי", "אוקימתא", "כרבי", "יהודה", "דאית", "ליה", "מוקצה", "אימא", "סיפא", "ובלבד", "שלא", "יתכוין", "לצוד", "אתאן", "לרבי", "שמעון", "דאמר", "דבר", "שאין", "מתכוין", "מותר"]
def paragraph21 : List String := ["ותסברא", "דרבי", "שמעון", "והא", "אביי", "ורבא", "דאמרי", "תרוייהו", "מודה", "רבי", "שמעון", "בפסיק", "רישיה", "ולא", "ימות"]

def words : List String := paragraph20 ++ paragraph21
abbrev permitted (intended inevitable : Bool) := !intended && !inevitable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 1 = ["שמעון"]) else
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["ורבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["דבר", "שאין", "מתכוין", "מותר"]) ∧
    (permitted i false = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 7 = ["מודה", "רבי", "שמעון", "בפסיק", "רישיה", "ולא", "ימות"]) ∧
    (permitted i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.InevitableResultConcession
