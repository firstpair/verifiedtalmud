import VerifiedTalmud.Catalog
/-! 70b:4–6. What was permitted for part of Shabbat stays permitted for all of it; flags: status at the start, status later. It stays prohibited for the whole Shabbat, as when gentiles surround two houses with a partition on Shabbat. -/
namespace Talmud.PermittedForPartOfShabbat
open Catalog

def paragraph4 : List String := ["כל", "שהותר", "למקצת", "שבת", "מותר", "לכל", "השבת", "כגון", "עירב", "דרך", "הפתח", "ונסתם", "הפתח", "עירב", "דרך", "חלון", "ונסתם", "חלון"]
def paragraph5 : List String := ["זה", "הכלל", "לאתויי", "מבוי", "שניטלו", "קורותיו", "או", "לחייו"]
def paragraph6 : List String := ["כל", "שנאסר", "למקצת", "שבת", "נאסר", "לכל", "השבת", "כולה", "כגון", "שני", "בתים", "בשני", "צידי", "רה\"ר", "והקיפום", "נכרים", "מחיצה", "בשבת"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev statusAll (atStart later : Bool) : Bool := atStart

theorem textualCase (l : Bool) :
    ((words.drop 0).take 7 = ["כל", "שהותר", "למקצת", "שבת", "מותר", "לכל", "השבת"]) ∧
    (statusAll true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 26).take 8 = ["כל", "שנאסר", "למקצת", "שבת", "נאסר", "לכל", "השבת", "כולה"]) ∧
    (statusAll false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PermittedForPartOfShabbat
