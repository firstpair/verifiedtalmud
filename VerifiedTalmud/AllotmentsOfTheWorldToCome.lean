import VerifiedTalmud.Catalog
/-! 122a:7–8. The flags mark that a person holds land in the mountain, in the lowland and in the valley. In the future each person has all three. The flags mark that the land was divided among the tribes and that it was apportioned directly to persons. The baraita says it was divided only among the twelve tribes. -/
namespace Talmud.AllotmentsOfTheWorldToCome
open Catalog

def paragraph7 : List String := ["ולא", "כחלוקה", "של", "עולם", "הזה", "חלוקה", "של", "עולם", "הבא", "העולם", "הזה", "אדם", "יש", "לו", "שדה", "לבן", "אין", "לו", "שדה", "פרדס", "שדה", "פרדס", "אין", "לו", "שדה", "לבן", "לעולם", "הבא", "אין", "לך", "כל", "אחד", "ואחד", "שאין", "לו", "בהר", "ובשפלה", "ובעמק", "שנאמר", "(יחזקאל", "מח,", "לא)", "שער", "ראובן", "אחד", "שער", "יהודה", "אחד", "שער", "לוי", "אחד", "הקדוש", "ברוך", "הוא", "מחלק", "להן", "בעצמו", "שנאמר", "(יחזקאל", "מח,", "כט)", "ואלה", "מחלקותם", "נאם", "ה'"]
def paragraph8 : List String := ["קתני", "מיהת", "שבתחלה", "לא", "נתחלקה", "אלא", "לשנים", "עשר", "שבטים", "שמע", "מינה", "לשבטים", "איפלוג", "שמע", "מינה"]

def words : List String := paragraph7 ++ paragraph8
abbrev holdsAll (mountain lowland valley : Bool) : Bool := mountain && lowland && valley
abbrev dividedByTribe (byTribes byPersons : Bool) : Bool := byTribes && !byPersons

theorem textualCase (m l v : Bool) :
    ((words.drop 26).take 12 = ["לעולם", "הבא", "אין", "לך", "כל", "אחד", "ואחד", "שאין", "לו", "בהר", "ובשפלה", "ובעמק"]) ∧
    (holdsAll m l v = true ↔ m = true ∧ l = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> cases v <;> decide

theorem consequence (t p : Bool) :
    ((words.drop 68).take 6 = ["לא", "נתחלקה", "אלא", "לשנים", "עשר", "שבטים"]) ∧
    (dividedByTribe t p = true → p = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.AllotmentsOfTheWorldToCome
