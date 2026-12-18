import VerifiedTalmud.Catalog
/-! 52b:2–6. Beit Shammai’s ban removes the cup from use. Beit Hillel permits use because drips are uncommon. Compare exposure of liquid on the hands while preparing the cup. Treat each reason for preparing the cup before washing as independently sufficient. With the disputed cup excluded, the requirement to eat immediately after washing still supports that order. -/
namespace Talmud.TheCupAndTheOrderOfHandwashing
open Catalog

def paragraph2 : List String := ["במאי", "קא", "מיפלגי"]
def paragraph3 : List String := ["ב\"ש", "סברי", "אסור", "להשתמש", "בכלי", "שנטמאו", "אחוריו", "במשקין", "גזרה", "משום", "ניצוצות", "וליכא", "למגזר", "שמא", "יטמאו", "המשקין", "שבידים", "בכוס"]
def paragraph4 : List String := ["וב\"ה", "סברי", "מותר", "להשתמש", "בכלי", "שנטמאו", "אחוריו", "במשקין", "אמרי", "ניצוצות", "לא", "שכיחי", "ואיכא", "למיחש", "שמא", "יטמאו", "משקין", "שבידים", "מחמת", "הכוס"]
def paragraph5 : List String := ["ד\"א", "תכף", "לנט\"י", "סעודה"]
def paragraph6 : List String := ["מאי", "ד\"א", "ה\"ק", "להו", "ב\"ה", "לב\"ש", "לדידכו", "דאמריתו", "אסור", "להשתמש", "בכלי", "שאחוריו", "טמאין", "דגזרינן", "משום", "ניצוצות", "אפ\"ה", "הא", "עדיפא", "דתכף", "לנט\"י", "סעודה:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev concern1455 (cupAllowed wet : Bool) := cupAllowed && wet
abbrev prefer1455 (cupAllowed wet immediate : Bool) := concern1455 cupAllowed wet || immediate

theorem textualCase (w : Bool) :
    ((words.drop 3).take 8 = ["ב\"ש", "סברי", "אסור", "להשתמש", "בכלי", "שנטמאו", "אחוריו", "במשקין"] ∧
     (words.drop 21).take 8 = ["וב\"ה", "סברי", "מותר", "להשתמש", "בכלי", "שנטמאו", "אחוריו", "במשקין"]) ∧
    (concern1455 true w ≠ concern1455 false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w i : Bool) :
    ((words.drop 41).take 4 = ["ד\"א", "תכף", "לנט\"י", "סעודה"] ∧
     (words.drop 61).take 6 = ["אפ\"ה", "הא", "עדיפא", "דתכף", "לנט\"י", "סעודה:"]) ∧
    (prefer1455 false w i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.TheCupAndTheOrderOfHandwashing
