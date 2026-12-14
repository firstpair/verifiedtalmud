import VerifiedTalmud.Catalog
/-! 86b:4–5. The flag marks the view that one person may eat the offering in two places. The first flag marks a resolution; the passage leaves the question standing. Rav Kahana is not identified among his namesakes. -/
namespace Talmud.PartitionRemovedAtTheMeal
open Catalog

def paragraph4 : List String := ["היו", "יושבין", "ונסתלקה", "מחיצה", "ביניהן", "לדברי", "האומר", "האוכל", "אוכל", "בשני", "מקומות", "אוכלין", "לדברי", "האומר", "אין", "האוכל", "אוכל", "בשני", "מקומות", "אין", "אוכלין"]
def paragraph5 : List String := ["יתיב", "רב", "כהנא", "קא", "פשיט", "ליה", "מפשט", "א\"ל", "רב", "אשי", "לרב", "כהנא", "ותיבעי", "לך", "איבעיא", "סילוק", "מחיצה", "ועשיית", "מחיצה", "מי", "הוי", "כב'", "מקומות", "וכב'", "חבורות", "דמי", "או", "לא", "תיקו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayEat (twoPlacesAllowed : Bool) := twoPlacesAllowed
abbrev settled (resolved answer : Bool) := resolved && answer

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 29).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 7 = ["לדברי", "האומר", "האוכל", "אוכל", "בשני", "מקומות", "אוכלין"]) ∧
    (mayEat v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 49).take 1 = ["תיקו:"]) ∧
    (settled false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PartitionRemovedAtTheMeal
