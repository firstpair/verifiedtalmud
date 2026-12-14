import VerifiedTalmud.Catalog
/-! 18b:9–10. No court seats a king; the flags are king, High Priest, and a court for intercalating the year. On the Sanhedrin yes, but not on the court that intercalates the year, because of the cold (he would prefer a shorter winter). -/
namespace Talmud.KingAndHighPriestOnTheBench
open Catalog

def paragraph9 : List String := ["גופא", "אין", "מושיבין", "מלך", "בסנהדרין", "ולא", "מלך", "וכהן", "גדול", "בעיבור", "שנה", "מלך", "בסנהדרין", "דכתיב", "(שמות", "כג,", "ב)", "לא", "תענה", "על", "ריב", "לא", "תענה", "על", "רב"]
def paragraph10 : List String := ["לא", "מלך", "וכהן", "גדול", "בעיבור", "שנה", "מלך", "משום", "אפסניא", "כהן", "גדול", "משום", "צינה"]

def words : List String := paragraph9 ++ paragraph10
abbrev seated (king highPriest intercalation : Bool) : Bool := !king && (!highPriest || !intercalation)

theorem textualCase (h i : Bool) :
    ((words.drop 1).take 4 = ["אין", "מושיבין", "מלך", "בסנהדרין"]) ∧
    (seated true h i = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 34).take 4 = ["כהן", "גדול", "משום", "צינה"]) ∧
    (seated false true i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.KingAndHighPriestOnTheBench
