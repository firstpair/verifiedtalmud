import VerifiedTalmud.Catalog
/-! 55b:1–2, 55b:4. Separate transporting goods from working on the product. In the two cases of an Israelite working in impurity, carrying is distinguished from processing. Treading with a non-Jew is the separate opening case. In the objection a closed, full press prevents the flow that would matter to Rav Huna. This does not introduce a general requirement to reach the collecting pit. -/
namespace Talmud.CarryingAndProducing
open Catalog

def paragraph1 : List String := ["אבל", "לא", "בוצרין", "עמו", "ישראל", "שהוא", "עושה", "בטומאה", "לא", "דורכין", "ולא", "בוצרין", "עמו", "אבל", "מוליכין", "עמו", "חביות", "לגת", "ומביאין", "עמו", "מן", "הגת:"]
def paragraph2 : List String := ["נחתום", "שהוא", "עושה", "בטומאה", "לא", "לשין", "ולא", "עורכין", "עמו", "אבל", "מוליכין", "עמו", "פת", "לפלטר:"]
def paragraph4 : List String := ["ת\"ש", "ואינו", "עושה", "יין", "נסך", "עד", "שירד", "לבור", "ה\"נ", "בגת", "פקוקה", "ומלאה"]
def context55bp3 : List String := ["גמ׳", "אמר", "רב", "הונא", "יין", "כיון", "שהתחיל", "להמשך", "עושה", "יין", "נסך", "תנן", "לוקחים", "גת", "בעוטה", "מן", "העובד", "כוכבים", "ואע\"פ", "שנטל", "בידו", "ונתן", "לתפוח", "א\"ר", "הונא", "בגת", "פקוקה", "ומלאה"]
def context55ap12 : List String := ["דורכין", "עם", "העובד", "כוכבים", "בגת"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph4

def permitted (harvest tread carry outsider : Bool) :=
  !harvest && ((tread && outsider) || (carry && !tread))
def flows (blocked full : Bool) := !(blocked && full)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context55bp3.drop 1).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem assistance (person : Bool) :
    ((context55ap12.drop 0).take 5 = ["דורכין", "עם", "העובד", "כוכבים", "בגת"] ∧
     (words.drop 0).take 4 = ["אבל", "לא", "בוצרין", "עמו"] ∧
     (words.drop 8).take 7 = ["לא", "דורכין", "ולא", "בוצרין", "עמו", "אבל", "מוליכין"] ∧
     (words.drop 26).take 7 = ["לא", "לשין", "ולא", "עורכין", "עמו", "אבל", "מוליכין"]) ∧
    (permitted false false true person = true ∧ permitted true false false person = false ∧ permitted false true false person = person) := by
  refine ⟨by decide, ?_⟩
  cases person <;> decide

theorem press :
    (inPassage «rav-huna» = true ∧
     (context55bp3.drop 4).take 4 = ["יין", "כיון", "שהתחיל", "להמשך"] ∧
     (words.drop 37).take 7 = ["ואינו", "עושה", "יין", "נסך", "עד", "שירד", "לבור"] ∧
     (words.drop 45).take 3 = ["בגת", "פקוקה", "ומלאה"]) ∧
    (flows true true = false ∧ flows false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarryingAndProducing
